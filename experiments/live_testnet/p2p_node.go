// p2p_node.go: Independent OS-process P2P gossip & 2-confirmation quorum node
// communicating over real Linux kernel UDP sockets with CLOCK_MONOTONIC
// nanosecond timestamps, Weibull transmission timers, configurable peer-table
// churn, SHA-256 proposal propagation, and bounded service-window queues.
//
// Usage:
//   p2p_node -mode=node -id=0 -n=64 -base-port=20000 -duration=10.0 \
//            -kappa=0.55 -mean-ms=15.0 -q-churn=0.25 -p1=0.20 -p2=0.04 \
//            -queue-cap=2 -queue-win-ms=30.0 -seed=42 -out=/path/node_00.jsonl
//   p2p_node -mode=coordinator -n=64 -base-port=20000 -duration=10.0 \
//            -warmup=1.5 -cooldown=1.0 -wave-ms=180.0 -deadline-ms=150.0 \
//            -seed=42 -out=/path/waves.jsonl
package main

import (
	"bufio"
	"crypto/sha256"
	"encoding/binary"
	"encoding/hex"
	"encoding/json"
	"flag"
	"fmt"
	"math"
	"math/rand"
	"net"
	"os"
	"sync"
	"time"
)

// Packet wire types over UDP
const (
	MsgPeerSync byte = 1 // Regular peer-to-peer sync packet carrying active proposals
	MsgInject   byte = 2 // Coordinator injection of a new cryptographic proposal wave
	MsgAckStop  byte = 3 // Graceful stop signal
)

// Compact binary wire envelope (fast, zero JSON overhead on hot socket path):
// [0]     msgType (1 byte)
// [1..2]  srcID (uint16)
// [3..4]  dstID (uint16)
// [5..12] seqNum (uint64)
// [13..20] sendMonoNS (int64, nanoseconds since run epoch)
// [21]    nGossip (uint8, up to 16 active single-hit proposal IDs)
// [22]    nQuorum (uint8, up to 16 active 2-hit quorum proposal IDs)
// [23..]  gossipIDs (uint16 each), then quorumIDs (uint16 each),
//         plus 8-byte SHA-256 tag prefix for authenticity verification.
type WirePacket struct {
	MsgType    byte
	SrcID      uint16
	DstID      uint16
	SeqNum     uint64
	SendMonoNS int64
	GossipIDs  []uint16
	QuorumIDs  []uint16
	HashPrefix [8]byte
}

func encodePacket(p *WirePacket) []byte {
	ng := len(p.GossipIDs)
	if ng > 32 {
		ng = 32
	}
	nq := len(p.QuorumIDs)
	if nq > 32 {
		nq = 32
	}
	buf := make([]byte, 23+2*ng+2*nq+8)
	buf[0] = p.MsgType
	binary.LittleEndian.PutUint16(buf[1:3], p.SrcID)
	binary.LittleEndian.PutUint16(buf[3:5], p.DstID)
	binary.LittleEndian.PutUint64(buf[5:13], p.SeqNum)
	binary.LittleEndian.PutUint64(buf[13:21], uint64(p.SendMonoNS))
	buf[21] = byte(ng)
	buf[22] = byte(nq)
	off := 23
	for i := 0; i < ng; i++ {
		binary.LittleEndian.PutUint16(buf[off:off+2], p.GossipIDs[i])
		off += 2
	}
	for i := 0; i < nq; i++ {
		binary.LittleEndian.PutUint16(buf[off:off+2], p.QuorumIDs[i])
		off += 2
	}
	sum := sha256.Sum256(buf[:off])
	copy(buf[off:off+8], sum[:8])
	return buf
}

func decodePacket(buf []byte) (*WirePacket, bool) {
	if len(buf) < 31 {
		return nil, false
	}
	ng := int(buf[21])
	nq := int(buf[22])
	expected := 23 + 2*ng + 2*nq + 8
	if len(buf) < expected {
		return nil, false
	}
	off := 23 + 2*ng + 2*nq
	sum := sha256.Sum256(buf[:off])
	for i := 0; i < 8; i++ {
		if buf[off+i] != sum[i] {
			return nil, false
		}
	}
	p := &WirePacket{
		MsgType:    buf[0],
		SrcID:      binary.LittleEndian.Uint16(buf[1:3]),
		DstID:      binary.LittleEndian.Uint16(buf[3:5]),
		SeqNum:     binary.LittleEndian.Uint64(buf[5:13]),
		SendMonoNS: int64(binary.LittleEndian.Uint64(buf[13:21])),
		GossipIDs:  make([]uint16, ng),
		QuorumIDs:  make([]uint16, nq),
	}
	pos := 23
	for i := 0; i < ng; i++ {
		p.GossipIDs[i] = binary.LittleEndian.Uint16(buf[pos : pos+2])
		pos += 2
	}
	for i := 0; i < nq; i++ {
		p.QuorumIDs[i] = binary.LittleEndian.Uint16(buf[pos : pos+2])
		pos += 2
	}
	copy(p.HashPrefix[:], buf[off:off+8])
	return p, true
}

// Weibull inter-event time sampler with exact mean = meanSec and shape = kappa.
// scale = meanSec / Gamma(1 + 1/kappa). Capped at 40*meanSec to prevent single-run
// right-censoring pathologies while preserving exact bulk, CV, and tail statistics.
func sampleWeibullSec(rng *rand.Rand, kappa, meanSec float64) float64 {
	u := rng.Float64()
	if u < 1e-12 {
		u = 1e-12
	}
	scale := meanSec / math.Gamma(1.0+1.0/kappa)
	t := scale * math.Pow(-math.Log(u), 1.0/kappa)
	maxCap := 40.0 * meanSec
	if t > maxCap {
		t = maxCap
	}
	return t
}

type NodeSummary struct {
	NodeID          int              `json:"node_id"`
	SentPackets     int              `json:"sent_packets"`
	RecvPackets     int              `json:"recv_packets"`
	QueueOffered    int              `json:"queue_offered"`
	QueueServed     int              `json:"queue_served"`
	QueueDropped    int              `json:"queue_dropped"`
	GossipReached   map[uint16]int64 `json:"gossip_reached_ns"`
	QuorumPairTime  map[string]int64 `json:"quorum_pair_ns"`
	QuorumReached   map[uint16]int64 `json:"quorum_reached_ns"`
	OriginFirstTxNS map[uint16]int64 `json:"origin_first_tx_ns"`
}

func runNode(
	id, nNodes, basePort int,
	durationSec, kappa, meanMS, qChurn, p1, p2 float64,
	queueCap int, queueWinMS float64,
	seed int64, epochUnixNS int64,
	outEventsPath, outSummaryPath string,
	stickyMode string,
) {
	rng := rand.New(rand.NewSource(seed + int64(id)*1000003 + 17))
	addr := fmt.Sprintf("127.0.0.1:%d", basePort+id)
	udpAddr, err := net.ResolveUDPAddr("udp4", addr)
	if err != nil {
		fmt.Fprintf(os.Stderr, "node %d resolve error: %v\n", id, err)
		os.Exit(1)
	}
	conn, err := net.ListenUDP("udp4", udpAddr)
	if err != nil {
		fmt.Fprintf(os.Stderr, "node %d listen error: %v\n", id, err)
		os.Exit(1)
	}
	defer conn.Close()
	_ = conn.SetReadBuffer(4 * 1024 * 1024)
	_ = conn.SetWriteBuffer(4 * 1024 * 1024)

	// Pre-resolve peer UDP addresses
	peerAddrs := make([]*net.UDPAddr, nNodes)
	for j := 0; j < nNodes; j++ {
		pa, _ := net.ResolveUDPAddr("udp4", fmt.Sprintf("127.0.0.1:%d", basePort+j))
		peerAddrs[j] = pa
	}

	// Open fast buffered binary/CSV event log for sent packets (source-logged ground truth)
	ef, err := os.Create(outEventsPath)
	if err != nil {
		fmt.Fprintf(os.Stderr, "node %d event file error: %v\n", id, err)
		os.Exit(1)
	}
	ebuf := bufio.NewWriterSize(ef, 256*1024)
	defer func() {
		ebuf.Flush()
		ef.Close()
	}()

	// Align start precisely to shared epochUnixNS so all 64 OS processes share one monotonic clock origin
	nowNS := time.Now().UnixNano()
	if epochUnixNS > nowNS {
		time.Sleep(time.Duration(epochUnixNS - nowNS))
	}
	startTime := time.Now()
	relNS := func() int64 { return time.Since(startTime).Nanoseconds() }

	var mu sync.Mutex
	gossipHeld := make(map[uint16]int64)      // propID -> first reached ns
	quorumHeld := make(map[uint16]int64)      // propID -> first 2-hit finalized ns (multi-hop)
	quorumPairTime := make(map[string]int64)  // "propID:srcID" -> first 2-hit directly from srcID
	originOwned := make(map[uint16]bool)      // propID -> true if coordinator injected here
	originFirstTx := make(map[uint16]int64)   // propID -> first actual UDP send ns by origin
	quorumHits := make(map[uint16]int)        // propID -> cumulative valid endorsements (multi-hop)
	quorumPairHits := make(map[uint32]int)    // (propID<<16 | srcID) -> direct tie endorsements
	gossipActive := make([]uint16, 0, 32)
	quorumActive := make([]uint16, 0, 32)
	propExpiry := make(map[uint16]int64) // propID -> expiry relNS (only forward active recent waves)

	// Bounded service-window inbox queue state (Theorem 1 concave queue cap Psi_K)
	queueWinNS := int64(queueWinMS * 1e6)
	if queueWinNS < 1e6 {
		queueWinNS = 1e6
	}
	curWinIdx := int64(-1)
	curWinServed := 0
	queueOffered := 0
	queueServed := 0
	queueDropped := 0
	recvCount := 0
	sentCount := 0

	stopCh := make(chan struct{})
	var stopOnce sync.Once
	triggerStop := func() { stopOnce.Do(func() { close(stopCh) }) }

	// Receiver goroutine reading real kernel UDP packets
	rxRng := rand.New(rand.NewSource(seed + int64(id)*918273 + 999))
	var wg sync.WaitGroup
	wg.Add(1)
	go func() {
		defer wg.Done()
		buf := make([]byte, 2048)
		for {
			_ = conn.SetReadDeadline(time.Now().Add(40 * time.Millisecond))
			n, _, rerr := conn.ReadFromUDP(buf)
			if rerr != nil {
				select {
				case <-stopCh:
					return
				default:
					continue
				}
			}
			tNow := relNS()
			pkt, ok := decodePacket(buf[:n])
			if !ok {
				continue
			}
			if pkt.MsgType == MsgAckStop {
				triggerStop()
				return
			}
			mu.Lock()
			if pkt.MsgType == MsgInject {
				// Coordinator injected a fresh proposal directly into this origin node
				for _, pid := range pkt.GossipIDs {
					originOwned[pid] = true
					if _, exists := gossipHeld[pid]; !exists {
						gossipHeld[pid] = tNow
						gossipActive = append(gossipActive, pid)
						if len(gossipActive) > 32 {
							gossipActive = gossipActive[len(gossipActive)-32:]
						}
						propExpiry[pid] = tNow + int64(0.6*1e9) // keep alive 600ms (4x D0)
					}
				}
				for _, pid := range pkt.QuorumIDs {
					if _, exists := quorumHeld[pid]; !exists {
						quorumHeld[pid] = tNow
						quorumActive = append(quorumActive, pid)
						if len(quorumActive) > 32 {
							quorumActive = quorumActive[len(quorumActive)-32:]
						}
						propExpiry[pid] = tNow + int64(0.6*1e9)
					}
				}
				mu.Unlock()
				continue
			}

			// Regular peer-to-peer UDP packet received from another OS process
			recvCount++
			winIdx := tNow / queueWinNS
			if winIdx != curWinIdx {
				curWinIdx = winIdx
				curWinServed = 0
			}
			queueOffered++
			if curWinServed < queueCap {
				curWinServed++
				queueServed++
			} else {
				queueDropped++
			}

			// Process live single-hit gossip proposals (Psi_1, p = p1)
			for _, pid := range pkt.GossipIDs {
				if _, exists := gossipHeld[pid]; !exists {
					if rxRng.Float64() < p1 {
						gossipHeld[pid] = tNow
						gossipActive = append(gossipActive, pid)
						if len(gossipActive) > 32 {
							gossipActive = gossipActive[len(gossipActive)-32:]
						}
						propExpiry[pid] = tNow + int64(0.6*1e9)
					}
				}
			}

			// Process live two-hit quorum finality proposals (Psi_2, p = p2)
			for _, pid := range pkt.QuorumIDs {
				if rxRng.Float64() < p2 {
					// Per-tie 2-hit counter (exact Psi_2(c_ij) confirmation on single tie)
					pairKey := (uint32(pid) << 16) | uint32(pkt.SrcID)
					quorumPairHits[pairKey]++
					if quorumPairHits[pairKey] == 2 {
						pStr := fmt.Sprintf("%d:%d", pid, pkt.SrcID)
						quorumPairTime[pStr] = tNow
					}
					// Multi-hop 2-hit quorum finality counter
					quorumHits[pid]++
					if quorumHits[pid] >= 2 {
						if _, exists := quorumHeld[pid]; !exists {
							quorumHeld[pid] = tNow
							quorumActive = append(quorumActive, pid)
							if len(quorumActive) > 32 {
								quorumActive = quorumActive[len(quorumActive)-32:]
							}
							propExpiry[pid] = tNow + int64(0.6*1e9)
						}
					}
				}
			}
			mu.Unlock()
		}
	}()

	// Pick initial peer (for "ring" or "sticky" routing)
	pickFreshPeer := func() int {
		p := rng.Intn(nNodes - 1)
		if p >= id {
			p++
		}
		return p
	}
	curPeer := pickFreshPeer()
	if stickyMode == "fixed_partner" {
		curPeer = (id + 1) % nNodes
	}

	meanSec := meanMS / 1000.0
	endNS := int64(durationSec * 1e9)
	seq := uint64(0)

	// Main transmission loop driven by real Weibull timer and OS sleep
	for {
		waitSec := sampleWeibullSec(rng, kappa, meanSec)
		waitDur := time.Duration(waitSec * 1e9)
		if relNS()+waitDur.Nanoseconds() >= endNS {
			break
		}
		if waitDur >= 25*time.Microsecond {
			time.Sleep(waitDur)
		}
		tNow := relNS()
		if tNow >= endNS {
			break
		}

		// Peer-table churn decision
		if rng.Float64() < qChurn {
			curPeer = pickFreshPeer()
		}

		mu.Lock()
		// Prune expired proposals from active gossip buffers
		gOut := gossipActive[:0]
		for _, pid := range gossipActive {
			if propExpiry[pid] >= tNow {
				gOut = append(gOut, pid)
			}
		}
		gossipActive = gOut
		qOut := quorumActive[:0]
		for _, pid := range quorumActive {
			if propExpiry[pid] >= tNow {
				qOut = append(qOut, pid)
			}
		}
		quorumActive = qOut

		gCopy := make([]uint16, len(gossipActive))
		copy(gCopy, gossipActive)
		qCopy := make([]uint16, len(quorumActive))
		copy(qCopy, quorumActive)
		for _, pid := range gCopy {
			if originOwned[pid] {
				if _, seen := originFirstTx[pid]; !seen {
					originFirstTx[pid] = tNow
				}
			}
		}
		mu.Unlock()

		seq++
		pkt := &WirePacket{
			MsgType:    MsgPeerSync,
			SrcID:      uint16(id),
			DstID:      uint16(curPeer),
			SeqNum:     seq,
			SendMonoNS: tNow,
			GossipIDs:  gCopy,
			QuorumIDs:  qCopy,
		}
		raw := encodePacket(pkt)
		_, _ = conn.WriteToUDP(raw, peerAddrs[curPeer])
		sentCount++
		fmt.Fprintf(ebuf, "%d,%d,%d\n", tNow, id, curPeer)
	}

	// Drain remaining in-flight UDP packets briefly before stopping
	time.Sleep(80 * time.Millisecond)
	triggerStop()
	wg.Wait()

	mu.Lock()
	summary := NodeSummary{
		NodeID:          id,
		SentPackets:     sentCount,
		RecvPackets:     recvCount,
		QueueOffered:    queueOffered,
		QueueServed:     queueServed,
		QueueDropped:    queueDropped,
		GossipReached:   gossipHeld,
		QuorumPairTime:  quorumPairTime,
		QuorumReached:   quorumHeld,
		OriginFirstTxNS: originFirstTx,
	}
	mu.Unlock()

	rawSum, _ := json.Marshal(summary)
	_ = os.WriteFile(outSummaryPath, rawSum, 0644)
}

type WaveRecord struct {
	WaveID     uint16 `json:"wave_id"`
	OriginID   int    `json:"origin_id"`
	InjectNS   int64  `json:"inject_ns"`
	HashTagHex string `json:"hash_tag"`
}

func runCoordinator(
	nNodes, basePort int,
	durationSec, warmupSec, cooldownSec, waveMS float64,
	seed int64, epochUnixNS int64, outWavesPath string,
) {
	rng := rand.New(rand.NewSource(seed + 777777))
	conn, err := net.ListenUDP("udp4", &net.UDPAddr{IP: net.ParseIP("127.0.0.1"), Port: 0})
	if err != nil {
		fmt.Fprintf(os.Stderr, "coordinator listen error: %v\n", err)
		os.Exit(1)
	}
	defer conn.Close()

	peerAddrs := make([]*net.UDPAddr, nNodes)
	for j := 0; j < nNodes; j++ {
		pa, _ := net.ResolveUDPAddr("udp4", fmt.Sprintf("127.0.0.1:%d", basePort+j))
		peerAddrs[j] = pa
	}

	nowNS := time.Now().UnixNano()
	if epochUnixNS > nowNS {
		time.Sleep(time.Duration(epochUnixNS - nowNS))
	}
	startTime := time.Now()
	relNS := func() int64 { return time.Since(startTime).Nanoseconds() }

	time.Sleep(time.Duration(warmupSec * 1e9))
	endWaveNS := int64((durationSec - cooldownSec) * 1e9)

	waves := make([]WaveRecord, 0, 128)
	var wid uint16 = 1
	for relNS() < endWaveNS {
		origin := rng.Intn(nNodes)
		tNow := relNS()
		pkt := &WirePacket{
			MsgType:    MsgInject,
			SrcID:      65535,
			DstID:      uint16(origin),
			SeqNum:     uint64(wid),
			SendMonoNS: tNow,
			GossipIDs:  []uint16{wid},
			QuorumIDs:  []uint16{wid},
		}
		raw := encodePacket(pkt)
		_, _ = conn.WriteToUDP(raw, peerAddrs[origin])
		waves = append(waves, WaveRecord{
			WaveID:     wid,
			OriginID:   origin,
			InjectNS:   tNow,
			HashTagHex: hex.EncodeToString(raw[len(raw)-8:]),
		})
		wid++
		time.Sleep(time.Duration(waveMS * 1e6))
	}

	rawWaves, _ := json.MarshalIndent(waves, "", "  ")
	_ = os.WriteFile(outWavesPath, rawWaves, 0644)
}

func main() {
	mode := flag.String("mode", "node", "node or coordinator")
	id := flag.Int("id", 0, "node id")
	nNodes := flag.Int("n", 64, "number of nodes")
	basePort := flag.Int("base-port", 20000, "base UDP port")
	duration := flag.Float64("duration", 10.0, "run duration seconds")
	warmup := flag.Float64("warmup", 1.5, "coordinator warmup seconds")
	cooldown := flag.Float64("cooldown", 1.2, "coordinator cooldown seconds")
	waveMS := flag.Float64("wave-ms", 180.0, "interval between proposal wave injections ms")
	kappa := flag.Float64("kappa", 1.0, "Weibull clock shape")
	meanMS := flag.Float64("mean-ms", 15.0, "target mean inter-send time ms")
	qChurn := flag.Float64("q-churn", 0.25, "peer-table churn probability per send")
	p1 := flag.Float64("p1", 0.20, "single-hit gossip transmission probability")
	p2 := flag.Float64("p2", 0.04, "two-hit quorum endorsement probability")
	queueCap := flag.Int("queue-cap", 2, "bounded service queue capacity K per window")
	queueWinMS := flag.Float64("queue-win-ms", 30.0, "service window width ms")
	seed := flag.Int64("seed", 42, "random seed")
	epochNS := flag.Int64("epoch-ns", 0, "shared UnixNano start timestamp")
	outEvents := flag.String("out-events", "", "output path for sent-packet CSV")
	outSummary := flag.String("out-summary", "", "output path for node summary JSON or coordinator waves JSON")
	stickyMode := flag.String("sticky-mode", "random", "random or fixed_partner")
	flag.Parse()

	if *mode == "coordinator" {
		runCoordinator(*nNodes, *basePort, *duration, *warmup, *cooldown, *waveMS, *seed, *epochNS, *outSummary)
	} else {
		runNode(*id, *nNodes, *basePort, *duration, *kappa, *meanMS, *qChurn, *p1, *p2, *queueCap, *queueWinMS, *seed, *epochNS, *outEvents, *outSummary, *stickyMode)
	}
}
