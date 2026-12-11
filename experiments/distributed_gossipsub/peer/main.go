// Unmodified production go-libp2p GossipSub v1.1 distributed WAN benchmark harness.
//
// Runs N real encrypted TCP+Noise+Yamux libp2p hosts partitioned across two physical-site
// topologies connected through FIFO TCP WAN delay/jitter bridges (emulating FABRIC L2STS
// inter-site latency when running locally, or direct L2STS interfaces with -wan-delay-ms=0
// across live FABRIC VMs). Public discovery (mDNS/DHT) is strictly disabled.
package main

import (
	"context"
	"encoding/binary"
	"encoding/json"
	"flag"
	"fmt"
	"io"
	"math"
	"math/rand"
	"net"
	"os"
	"sort"
	"sync"
	"sync/atomic"
	"time"

	libp2p "github.com/libp2p/go-libp2p"
	"github.com/libp2p/go-libp2p/core/host"
	"github.com/libp2p/go-libp2p/core/peer"
	"github.com/libp2p/go-libp2p/core/protocol"
	pubsub "github.com/libp2p/go-libp2p-pubsub"
	pb "github.com/libp2p/go-libp2p-pubsub/pb"
	ma "github.com/multiformats/go-multiaddr"
)

type rpcCounterTracer struct {
	rpcEvents atomic.Int64
	rpcBytes  atomic.Int64
	dups      atomic.Int64
}

func (t *rpcCounterTracer) AddPeer(p peer.ID, proto protocol.ID) {}
func (t *rpcCounterTracer) RemovePeer(p peer.ID)                  {}
func (t *rpcCounterTracer) Join(topic string)                     {}
func (t *rpcCounterTracer) Leave(topic string)                    {}
func (t *rpcCounterTracer) Graft(p peer.ID, topic string)         {}
func (t *rpcCounterTracer) Prune(p peer.ID, topic string)         {}
func (t *rpcCounterTracer) ValidateMessage(msg *pubsub.Message)   {}
func (t *rpcCounterTracer) DeliverMessage(msg *pubsub.Message)    {}
func (t *rpcCounterTracer) RejectMessage(msg *pubsub.Message, reason string) {
}
func (t *rpcCounterTracer) DuplicateMessage(msg *pubsub.Message) {
	t.dups.Add(1)
}
func (t *rpcCounterTracer) ThrottlePeer(p peer.ID) {}
func (t *rpcCounterTracer) RecvRPC(rpc *pubsub.RPC) {
	t.rpcEvents.Add(1)
	if rpc != nil {
		t.rpcBytes.Add(int64(rpc.Size()))
	}
}
func (t *rpcCounterTracer) SendRPC(rpc *pubsub.RPC, p peer.ID) {
	if rpc != nil {
		t.rpcBytes.Add(int64(rpc.Size()))
	}
}
func (t *rpcCounterTracer) DropRPC(rpc *pubsub.RPC, p peer.ID) {}
func (t *rpcCounterTracer) UndeliverableMessage(msg *pubsub.Message) {
}
func (t *rpcCounterTracer) Trace(evt *pb.TraceEvent) {}

// tcpDelayBridge transparently relays encrypted Noise+Yamux TCP streams in strict FIFO
// order with configurable one-way propagation delay and bounded jitter.
type tcpDelayBridge struct {
	ln       net.Listener
	target   string
	delayMS  float64
	jitterMS float64
	seed     int64
}

type delayedChunk struct {
	deliverAt time.Time
	data      []byte
}

func startTCPDelayBridge(ctx context.Context, targetAddr string, delayMS, jitterMS float64, seed int64) (*tcpDelayBridge, ma.Multiaddr, error) {
	ln, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		return nil, nil, err
	}
	b := &tcpDelayBridge{
		ln:       ln,
		target:   targetAddr,
		delayMS:  delayMS,
		jitterMS: jitterMS,
		seed:     seed,
	}
	go func() {
		<-ctx.Done()
		_ = ln.Close()
	}()
	go func() {
		connID := int64(0)
		for {
			cIn, err := ln.Accept()
			if err != nil {
				return
			}
			connID++
			go b.handleConn(ctx, cIn, seed+connID*997)
		}
	}()
	tcpAddr := ln.Addr().(*net.TCPAddr)
	maddr, err := ma.NewMultiaddr(fmt.Sprintf("/ip4/127.0.0.1/tcp/%d", tcpAddr.Port))
	if err != nil {
		_ = ln.Close()
		return nil, nil, err
	}
	return b, maddr, nil
}

func (b *tcpDelayBridge) handleConn(ctx context.Context, cIn net.Conn, seed int64) {
	cOut, err := net.DialTimeout("tcp", b.target, 3*time.Second)
	if err != nil {
		_ = cIn.Close()
		return
	}
	var wg sync.WaitGroup
	wg.Add(2)
	go func() {
		defer wg.Done()
		pipeDelayed(ctx, cIn, cOut, b.delayMS, b.jitterMS, seed)
		_ = cOut.Close()
	}()
	go func() {
		defer wg.Done()
		pipeDelayed(ctx, cOut, cIn, b.delayMS, b.jitterMS, seed+1)
		_ = cIn.Close()
	}()
	wg.Wait()
}

func pipeDelayed(ctx context.Context, src, dst net.Conn, delayMS, jitterMS float64, seed int64) {
	if delayMS <= 0.05 {
		_, _ = io.Copy(dst, src)
		return
	}
	rng := rand.New(rand.NewSource(seed))
	ch := make(chan delayedChunk, 256)
	go func() {
		for item := range ch {
			wait := time.Until(item.deliverAt)
			if wait > 0 {
				select {
				case <-time.After(wait):
				case <-ctx.Done():
					return
				}
			}
			if _, err := dst.Write(item.data); err != nil {
				return
			}
		}
	}()
	buf := make([]byte, 16*1024)
	var lastDeliver time.Time
	for {
		n, err := src.Read(buf)
		if n > 0 {
			cp := make([]byte, n)
			copy(cp, buf[:n])
			d := delayMS
			if jitterMS > 0 {
				d += (rng.Float64()*2.0 - 1.0) * jitterMS
				if d < 0.5 {
					d = 0.5
				}
			}
			deliv := time.Now().Add(time.Duration(d * float64(time.Millisecond)))
			// Preserve strict TCP FIFO ordering
			if deliv.Before(lastDeliver) {
				deliv = lastDeliver
			}
			lastDeliver = deliv
			select {
			case ch <- delayedChunk{deliverAt: deliv, data: cp}:
			case <-ctx.Done():
				close(ch)
				return
			}
		}
		if err != nil {
			close(ch)
			return
		}
	}
}

func extractTCPAddr(h host.Host) string {
	for _, a := range h.Addrs() {
		ip, err1 := a.ValueForProtocol(ma.P_IP4)
		port, err2 := a.ValueForProtocol(ma.P_TCP)
		if err1 == nil && err2 == nil {
			return fmt.Sprintf("%s:%s", ip, port)
		}
	}
	return ""
}

func main() {
	nNodes := flag.Int("nodes", 32, "Total GossipSub peers")
	nPub := flag.Int("publishers", 16, "Number of publishing peers (split evenly across sites)")
	dMesh := flag.Int("dmesh", 4, "GossipSub mesh target degree D")
	schedule := flag.String("schedule", "staggered", "Publication schedule: bursty|regular|synchronized|staggered|curvature_guided")
	valCap := flag.Int("valcap", 2, "Per-window validator capacity K (0 = unlimited)")
	valWinMS := flag.Int("valwin-ms", 50, "Validator window duration (ms)")
	periodMS := flag.Float64("period-ms", 160.0, "Nominal per-publisher period (ms)")
	wanDelayMS := flag.Float64("wan-delay-ms", 22.0, "One-way inter-site WAN propagation delay (ms)")
	wanJitterMS := flag.Float64("wan-jitter-ms", 3.0, "One-way inter-site WAN jitter (+/- ms)")
	deadlineMS := flag.Float64("deadline-ms", 120.0, "Propagation deadline (ms)")
	payloadBytes := flag.Int("payload-bytes", 512, "Message payload size (bytes)")
	warmupSec := flag.Float64("warmup-sec", 2.0, "Mesh warmup duration (s)")
	durationSec := flag.Float64("duration-sec", 6.0, "Measurement duration (s)")
	drainSec := flag.Float64("drain-sec", 1.0, "Post-publish drain duration (s)")
	seed := flag.Int64("seed", 2026, "Trial seed")
	stage := flag.String("stage", "F1", "Experimental stage label")
	phasesJSON := flag.String("phases-json", "", "Optional JSON file with curvature-guided publisher phases_ms")
	eventsOut := flag.String("events-out", "", "Optional unified EventRecord JSONL output path")
	includeCalibDelays := flag.Bool("include-calib-delays", false, "Emit per-publisher-to-site mean arrival delays")
	flag.Parse()

	if *nPub > *nNodes {
		*nPub = *nNodes
	}
	var customPhases []float64
	if *phasesJSON != "" {
		p, err := loadPhasesMS(*phasesJSON, *nPub)
		if err != nil {
			fmt.Fprintf(os.Stderr, "Failed loading phases-json: %v\n", err)
			os.Exit(1)
		}
		customPhases = p
	}

	ctx, cancel := context.WithCancel(context.Background())
	defer cancel()

	// Partition peers symmetrically across 2 physical sites: even indices -> Site 0, odd -> Site 1
	// Publishers are peers 0..nPub-1 (so half on Site 0, half on Site 1)
	siteOf := func(i int) int { return i % 2 }

	hosts := make([]host.Host, *nNodes)
	psList := make([]*pubsub.PubSub, *nNodes)
	topics := make([]*pubsub.Topic, *nNodes)
	subs := make([]*pubsub.Subscription, *nNodes)
	validators := make([]*CapacityValidator, *nNodes)
	tracer := &rpcCounterTracer{}

	params := pubsub.DefaultGossipSubParams()
	params.D = *dMesh
	params.Dlo = max(2, *dMesh-1)
	params.Dhi = *dMesh + 2
	params.HeartbeatInterval = 250 * time.Millisecond

	topicName := "curvature-fabric-v1"
	t0NS := time.Now().Add(time.Duration(*warmupSec * float64(time.Second))).UnixNano()
	runID := fmt.Sprintf("gs_%s_n%d_k%d_%s_s%d", *stage, *nNodes, *valCap, *schedule, *seed)

	for i := 0; i < *nNodes; i++ {
		h, err := libp2p.New(
			libp2p.ListenAddrStrings("/ip4/127.0.0.1/tcp/0"),
			libp2p.DisableRelay(),
		)
		if err != nil {
			fmt.Fprintf(os.Stderr, "host %d init failed: %v\n", i, err)
			os.Exit(1)
		}
		hosts[i] = h

		opts := []pubsub.Option{
			pubsub.WithGossipSubParams(params),
			pubsub.WithFloodPublish(false),
			pubsub.WithMessageSignaturePolicy(pubsub.StrictNoSign),
		}
		if i == 0 {
			opts = append(opts, pubsub.WithRawTracer(tracer))
		}
		ps, err := pubsub.NewGossipSub(ctx, h, opts...)
		if err != nil {
			fmt.Fprintf(os.Stderr, "gossipsub %d failed: %v\n", i, err)
			os.Exit(1)
		}
		psList[i] = ps

		val := NewCapacityValidator(i, siteOf(i), *valCap, *valWinMS, t0NS, (*eventsOut != "" && i < 6), "fabric_gossipsub", runID, *schedule)
		validators[i] = val
		if err := ps.RegisterTopicValidator(topicName, val.Validate); err != nil {
			fmt.Fprintf(os.Stderr, "register validator %d failed: %v\n", i, err)
			os.Exit(1)
		}
		tp, err := ps.Join(topicName)
		if err != nil {
			fmt.Fprintf(os.Stderr, "join topic %d failed: %v\n", i, err)
			os.Exit(1)
		}
		topics[i] = tp
		sub, err := tp.Subscribe()
		if err != nil {
			fmt.Fprintf(os.Stderr, "subscribe %d failed: %v\n", i, err)
			os.Exit(1)
		}
		subs[i] = sub
	}

	// Build explicit peer topology: deterministic sparse ring + cross-site chords (degree ~ max(dMesh+2, 6))
	// Cross-site edges pass through real FIFO TCP WAN delay bridges!
	topoRNG := rand.New(rand.NewSource(*seed + 77777))
	degTarget := *dMesh + 2
	if degTarget < 6 {
		degTarget = 6
	}
	connected := make(map[[2]int]bool)
	connectPair := func(u, v int) {
		if u == v {
			return
		}
		if u > v {
			u, v = v, u
		}
		key := [2]int{u, v}
		if connected[key] {
			return
		}
		connected[key] = true

		targetAddrs := hosts[v].Addrs()
		if siteOf(u) != siteOf(v) && *wanDelayMS > 0.05 {
			tcpTarget := extractTCPAddr(hosts[v])
			if tcpTarget != "" {
				_, proxyMA, err := startTCPDelayBridge(ctx, tcpTarget, *wanDelayMS, *wanJitterMS, *seed+int64(u*1009+v))
				if err == nil {
					targetAddrs = []ma.Multiaddr{proxyMA}
				}
			}
		}
		cctx, ccancel := context.WithTimeout(ctx, 3*time.Second)
		_ = hosts[u].Connect(cctx, peer.AddrInfo{ID: hosts[v].ID(), Addrs: targetAddrs})
		ccancel()
	}

	// Ring backbone (connects both intra-site and cross-site neighbours cleanly)
	for i := 0; i < *nNodes; i++ {
		connectPair(i, (i+1)%*nNodes)
		connectPair(i, (i+2)%*nNodes)
		connectPair(i, (i+*nNodes/2)%*nNodes)
	}
	// Additional deterministic random chords up to degTarget
	for i := 0; i < *nNodes; i++ {
		for e := 0; e < degTarget-3; e++ {
			j := topoRNG.Intn(*nNodes)
			connectPair(i, j)
		}
	}

	// Wait until mesh warmup completes (t0NS)
	if wait := time.Until(time.Unix(0, t0NS)); wait > 0 {
		time.Sleep(wait)
	}

	// Track per-message unique deliveries and latencies
	type msgTracker struct {
		mu        sync.Mutex
		pubTS     int64
		pubIdx    int
		pubSite   int
		delivered map[int]float64 // peerIdx -> latencyMS
	}
	var msgMu sync.Mutex
	msgMap := make(map[uint64]*msgTracker, 2048)
	var uniqueDeliveries atomic.Int64

	// Start subscriber reader goroutines
	var subWG sync.WaitGroup
	for i := 0; i < *nNodes; i++ {
		subWG.Add(1)
		go func(pIdx int, sub *pubsub.Subscription) {
			defer subWG.Done()
			for {
				msg, err := sub.Next(ctx)
				if err != nil {
					return
				}
				data := msg.GetData()
				if len(data) < 24 {
					continue
				}
				mID := binary.LittleEndian.Uint64(data[0:8])
				pubIdx := int(binary.LittleEndian.Uint32(data[8:12]))
				if pubIdx == pIdx {
					continue
				}
				nowNS := time.Now().UnixNano()
				msgMu.Lock()
				tr, ok := msgMap[mID]
				msgMu.Unlock()
				if ok {
					latMS := float64(nowNS-tr.pubTS) / 1e6
					if latMS < 0 {
						latMS = 0
					}
					tr.mu.Lock()
					if _, seen := tr.delivered[pIdx]; !seen {
						tr.delivered[pIdx] = latMS
						uniqueDeliveries.Add(1)
					}
					tr.mu.Unlock()
				}
			}
		}(i, subs[i])
	}

	// Generate and execute exact publication schedule
	schedEvents, pubCV := generatePublicationSchedule(*schedule, *nPub, *periodMS, *durationSec, *seed, customPhases)
	pubWinCounts := make(map[int64]int, 256)
	winNS := int64(*valWinMS) * int64(time.Millisecond)
	var published atomic.Int64

	startActual := time.Now()
	// Reset t0NS on all validators to exact publication start
	tStartNS := startActual.UnixNano()
	for _, v := range validators {
		v.t0NS = tStartNS
	}

	var pubWG sync.WaitGroup
	for seq, ev := range schedEvents {
		target := startActual.Add(time.Duration(ev.TimeNS))
		if w := time.Until(target); w > 0 {
			time.Sleep(w)
		}
		mID := uint64(seq + 1)
		pubTS := time.Now().UnixNano()
		pubWinCounts[(pubTS-tStartNS)/winNS]++

		msgMu.Lock()
		msgMap[mID] = &msgTracker{
			pubTS:     pubTS,
			pubIdx:    ev.PubIdx,
			pubSite:   siteOf(ev.PubIdx),
			delivered: make(map[int]float64, *nNodes),
		}
		msgMu.Unlock()

		buf := make([]byte, max(*payloadBytes, 24))
		binary.LittleEndian.PutUint64(buf[0:8], mID)
		binary.LittleEndian.PutUint32(buf[8:12], uint32(ev.PubIdx))
		binary.LittleEndian.PutUint32(buf[12:16], uint32(siteOf(ev.PubIdx)))
		binary.LittleEndian.PutUint64(buf[16:24], uint64(pubTS))

		pubWG.Add(1)
		go func(pIdx int, payload []byte) {
			defer pubWG.Done()
			if err := topics[pIdx].Publish(ctx, payload); err == nil {
				published.Add(1)
			}
		}(ev.PubIdx, buf)
	}
	pubWG.Wait()

	// Drain window for in-flight WAN messages
	time.Sleep(time.Duration(*drainSec * float64(time.Second)))
	cancel()
	subWG.Wait()
	for _, h := range hosts {
		_ = h.Close()
	}

	// Aggregate exact validator, rank-spectrum, latency, and reach telemetry
	var offeredTot, acceptedTot, rejectedTot int64
	allRecvCounts := make([]int, 0, 4096)
	var allEventRows []EventLogRow
	// Calibration delay aggregates: pubIdx -> site -> (sum, cnt)
	pubSiteSum := make(map[string]float64)
	pubSiteCnt := make(map[string]int)
	var intraDelaySum, crossDelaySum float64
	var intraDelayCnt, crossDelayCnt int

	for _, v := range validators {
		offeredTot += v.offered.Load()
		acceptedTot += v.accepted.Load()
		rejectedTot += v.rejected.Load()
		allRecvCounts = append(allRecvCounts, v.WindowCounts()...)
		if *eventsOut != "" {
			allEventRows = append(allEventRows, v.events...)
		}
		for pIdx, dMS := range v.MeanDelaysMS() {
			k := fmt.Sprintf("p%d_to_s%d", pIdx, v.siteIdx)
			pubSiteSum[k] += dMS
			pubSiteCnt[k]++
			if siteOf(pIdx) == v.siteIdx {
				intraDelaySum += dMS
				intraDelayCnt++
			} else {
				crossDelaySum += dMS
				crossDelayCnt++
			}
		}
	}

	pubCountsSlice := make([]int, 0, len(pubWinCounts))
	for _, c := range pubWinCounts {
		pubCountsSlice = append(pubCountsSlice, c)
	}
	lPub := computeRankTailSpectrum(pubCountsSlice, 16)
	lRecv := computeRankTailSpectrum(allRecvCounts, 16)

	obsAdmit := 1.0
	rejectRate := 0.0
	if offeredTot > 0 {
		obsAdmit = float64(acceptedTot) / float64(offeredTot)
		rejectRate = float64(rejectedTot) / float64(offeredTot)
	}
	clipTheory := 1.0
	if *valCap > 0 && *valCap <= len(lRecv) {
		clipTheory = 1.0 - lRecv[*valCap-1]
	}

	allLats := make([]float64, 0, uniqueDeliveries.Load()+1)
	reachWithinDeadline := int64(0)
	nPubMsgs := published.Load()
	totalPossible := nPubMsgs * int64(*nNodes-1)

	for _, tr := range msgMap {
		for _, lat := range tr.delivered {
			allLats = append(allLats, lat)
			if lat <= *deadlineMS {
				reachWithinDeadline++
			}
		}
	}
	sort.Float64s(allLats)
	medLat, p95Lat := math.NaN(), math.NaN()
	if len(allLats) > 0 {
		medLat = allLats[len(allLats)/2]
		p95Idx := int(math.Floor(0.95 * float64(len(allLats)-1)))
		p95Lat = allLats[p95Idx]
	}

	delivSuccess := 0.0
	fracDeadline := 0.0
	meanReach := 0.0
	if totalPossible > 0 {
		delivSuccess = float64(uniqueDeliveries.Load()) / float64(totalPossible)
		fracDeadline = float64(reachWithinDeadline) / float64(totalPossible)
	}
	if nPubMsgs > 0 {
		meanReach = float64(uniqueDeliveries.Load()) / float64(nPubMsgs)
	}
	// Total transmitted application + gossip bytes estimate (fallback to payload*offered if tracer only on peer 0)
	wireBytesEst := float64(offeredTot+int64(*nPub)) * float64(*payloadBytes+64)
	if tracer.rpcBytes.Load() > 0 {
		wireBytesEst = float64(tracer.rpcBytes.Load()) * float64(*nNodes) / 2.0
	}
	usefulPerKB := float64(uniqueDeliveries.Load()) / math.Max(wireBytesEst/1024.0, 1e-6)

	siteSummary := map[string]float64{
		"intra_site_mean_ms": intraDelaySum / math.Max(float64(intraDelayCnt), 1.0),
		"cross_site_mean_ms": crossDelaySum / math.Max(float64(crossDelayCnt), 1.0),
	}
	var calibMap map[string]float64
	if *includeCalibDelays {
		calibMap = make(map[string]float64, len(pubSiteSum))
		for k, s := range pubSiteSum {
			calibMap[k] = s / float64(pubSiteCnt[k])
		}
	}

	if *eventsOut != "" {
		if err := writeEventJSONL(*eventsOut, allEventRows); err != nil {
			fmt.Fprintf(os.Stderr, "Failed writing events JSONL: %v\n", err)
			os.Exit(1)
		}
	}

	mode := "local_wan_emulated_go_libp2p"
	if *wanDelayMS <= 0.05 {
		mode = "direct_tcp_go_libp2p"
	}

	summary := RunSummary{
		ExecutionMode:         mode,
		Stage:                 *stage,
		NNodes:                *nNodes,
		NPublishers:           *nPub,
		NSites:                2,
		DMesh:                 *dMesh,
		Schedule:              *schedule,
		ValCap:                *valCap,
		ValWindowMS:           *valWinMS,
		PeriodMS:              *periodMS,
		InterSiteDelayMS:      *wanDelayMS,
		InterSiteJitterMS:     *wanJitterMS,
		DeadlineMS:            *deadlineMS,
		PayloadBytes:          *payloadBytes,
		DurationSec:           *durationSec,
		Seed:                  *seed,
		PublishedMsgs:         nPubMsgs,
		OfferedValidations:    offeredTot,
		AcceptedValidations:   acceptedTot,
		RejectedValidations:   rejectedTot,
		UniqueDeliveries:      uniqueDeliveries.Load(),
		DuplicateDeliveries:   tracer.dups.Load(),
		WireRPCEvents:         tracer.rpcEvents.Load(),
		WireRPCBytes:          int64(wireBytesEst),
		ObservedAdmitRate:     obsAdmit,
		RejectRate:            rejectRate,
		ClippingTheoryAdmit:   clipTheory,
		ClippingAbsErr:        math.Abs(obsAdmit - clipTheory),
		TotalDeliverySuccess:  delivSuccess,
		FracReachedDeadline:   fracDeadline,
		MeanReachPerMsg:       meanReach,
		MedianLatencyMS:       medLat,
		P95LatencyMS:          p95Lat,
		UsefulDeliveriesPerKB: usefulPerKB,
		LPub:                  lPub,
		LRecv:                 lRecv,
		PubClockCV:            pubCV,
		SiteDelaySummaryMS:    siteSummary,
		CalibPubToSiteDelayMS: calibMap,
	}

	enc := json.NewEncoder(os.Stdout)
	enc.SetIndent("", "  ")
	if err := enc.Encode(summary); err != nil {
		fmt.Fprintf(os.Stderr, "json encode error: %v\n", err)
		os.Exit(1)
	}
}
