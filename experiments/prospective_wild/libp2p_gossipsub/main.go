// Unmodified production go-libp2p GossipSub v1.1 experiment harness.
//
// Launches N=32 real encrypted TCP+Noise+Yamux libp2p hosts running unmodified
// github.com/libp2p/go-libp2p-pubsub (GossipSub v1.1) — the same production
// gossip engine powering Ethereum Consensus, Filecoin, and IPFS. We write ZERO
// custom gossip routing, mesh grafting/pruning, IHAVE/IWANT, or duplicate-cache
// logic; we observe GossipSub's autonomous peer-to-peer RPCs via its official
// RawTracer API and apply only external mesh-degree, publish-clock, churn, and
// topic-validator rate-cap parameters.
package main

import (
	"bufio"
	"context"
	"encoding/binary"
	"encoding/json"
	"flag"
	"fmt"
	"math"
	"math/rand"
	"os"
	"sync"
	"sync/atomic"
	"time"

	libp2p "github.com/libp2p/go-libp2p"
	"github.com/libp2p/go-libp2p/core/host"
	"github.com/libp2p/go-libp2p/core/peer"
	"github.com/libp2p/go-libp2p/core/protocol"
	pubsub "github.com/libp2p/go-libp2p-pubsub"
)

type RunSummary struct {
	NNodes              int     `json:"n_nodes"`
	DMesh               int     `json:"d_mesh"`
	Kappa               float64 `json:"kappa"`
	MeanMS              float64 `json:"mean_ms"`
	ChurnSec            float64 `json:"churn_sec"`
	DurationSec         float64 `json:"duration_sec"`
	PublishedMsgs       int64   `json:"published_msgs"`
	UniqueDeliveries    int64   `json:"unique_deliveries"`
	DuplicateDeliveries int64   `json:"duplicate_deliveries"`
	RejectedMsgs        int64   `json:"rejected_msgs"`
	WireRPCEvents       int64   `json:"wire_rpc_events"`
	DupOverheadRatio    float64 `json:"dup_overhead_ratio"`
	RejectRate          float64 `json:"reject_rate"`
	MeanReachPerMsg     float64 `json:"mean_reach_per_msg"`
	MeanReachWithin20ms float64 `json:"mean_reach_within_20ms"`
	MeanLatencyMS       float64 `json:"mean_latency_ms"`
}

func sampleWeibullSec(rng *rand.Rand, kappa, meanSec float64) float64 {
	u := rng.Float64()
	if u < 1e-12 {
		u = 1e-12
	}
	scale := meanSec / math.Gamma(1.0+1.0/kappa)
	t := scale * math.Pow(-math.Log(u), 1.0/kappa)
	if t > 30.0*meanSec {
		t = 30.0 * meanSec
	}
	return t
}

type gossipTracer struct {
	nodeID      int
	start       time.Time
	peerToID    *sync.Map
	evCh        chan [3]int64
	deliverCnt  *int64
	dupCnt      *int64
	rejectCnt   *int64
	reachMu     *sync.Mutex
	reach20Map  map[uint32]int
	reachAllMap map[uint32]int
	latSumNS    *int64
	latCnt      *int64
}

var _ pubsub.RawTracer = (*gossipTracer)(nil)

func (t *gossipTracer) AddPeer(p peer.ID, proto protocol.ID)       {}
func (t *gossipTracer) RemovePeer(p peer.ID)                       {}
func (t *gossipTracer) Join(topic string)                          {}
func (t *gossipTracer) Leave(topic string)                         {}
func (t *gossipTracer) Graft(p peer.ID, topic string)              {}
func (t *gossipTracer) Prune(p peer.ID, topic string)              {}
func (t *gossipTracer) ValidateMessage(msg *pubsub.Message)        {}
func (t *gossipTracer) UndeliverableMessage(msg *pubsub.Message)   {}
func (t *gossipTracer) ThrottlePeer(p peer.ID)                     {}
func (t *gossipTracer) DropRPC(rpc *pubsub.RPC, p peer.ID)         {}
func (t *gossipTracer) RecvRPC(rpc *pubsub.RPC)                    {}

func (t *gossipTracer) DeliverMessage(msg *pubsub.Message) {
	atomic.AddInt64(t.deliverCnt, 1)
	if len(msg.Data) >= 12 {
		seq := binary.LittleEndian.Uint32(msg.Data[0:4])
		pubNS := int64(binary.LittleEndian.Uint64(msg.Data[4:12]))
		nowNS := time.Since(t.start).Nanoseconds()
		lat := nowNS - pubNS
		if lat >= 0 {
			atomic.AddInt64(t.latSumNS, lat)
			atomic.AddInt64(t.latCnt, 1)
		}
		t.reachMu.Lock()
		t.reachAllMap[seq]++
		if lat <= 20*1e6 {
			t.reach20Map[seq]++
		}
		t.reachMu.Unlock()
	}
}

func (t *gossipTracer) DuplicateMessage(msg *pubsub.Message) {
	atomic.AddInt64(t.dupCnt, 1)
}

func (t *gossipTracer) RejectMessage(msg *pubsub.Message, reason string) {
	atomic.AddInt64(t.rejectCnt, 1)
}

func (t *gossipTracer) SendRPC(rpc *pubsub.RPC, p peer.ID) {
	if rpc == nil || len(rpc.Publish) == 0 {
		return
	}
	v, ok := t.peerToID.Load(p)
	if !ok {
		return
	}
	dstID := int64(v.(int))
	nowNS := time.Since(t.start).Nanoseconds()
	for range rpc.Publish {
		select {
		case t.evCh <- [3]int64{nowNS, int64(t.nodeID), dstID}:
		default:
		}
	}
}

func main() {
	nNodes := flag.Int("n", 32, "number of libp2p GossipSub hosts")
	dMesh := flag.Int("d-mesh", 4, "GossipSub target mesh degree D")
	kappa := flag.Float64("kappa", 0.55, "external publish Weibull clock shape")
	meanMS := flag.Float64("mean-ms", 25.0, "external mean inter-publish time ms (network-wide)")
	churnSec := flag.Float64("churn-sec", 8.0, "peer connection churn interval sec")
	durationSec := flag.Float64("duration", 10.0, "measurement duration sec")
	valCap := flag.Int("val-cap", 4, "per-node topic validator max msgs per 50ms window")
	seed := flag.Int64("seed", 42, "random seed")
	outEvents := flag.String("out-events", "", "CSV output path for GossipSub wire RPC events")
	outSummary := flag.String("out-summary", "", "JSON output path for summary")
	flag.Parse()

	ctx, cancel := context.WithCancel(context.Background())
	defer cancel()

	rng := rand.New(rand.NewSource(*seed))
	startTime := time.Now()

	var peerToID sync.Map
	evCh := make(chan [3]int64, 500000)
	var deliverCnt, dupCnt, rejectCnt, latSumNS, latCnt, pubCnt int64
	var reachMu sync.Mutex
	reach20Map := make(map[uint32]int)
	reachAllMap := make(map[uint32]int)

	// Configure official unmodified GossipSub v1.1 parameters
	gsParams := pubsub.DefaultGossipSubParams()
	gsParams.D = *dMesh
	gsParams.Dlo = max(2, *dMesh-1)
	gsParams.Dhi = *dMesh + 2
	gsParams.Dlazy = *dMesh
	gsParams.HeartbeatInterval = 250 * time.Millisecond

	hosts := make([]host.Host, *nNodes)
	topics := make([]*pubsub.Topic, *nNodes)
	subs := make([]*pubsub.Subscription, *nNodes)
	topicName := "tn-nature-gossipsub-v1"

	for i := 0; i < *nNodes; i++ {
		h, err := libp2p.New(
			libp2p.ListenAddrStrings("/ip4/127.0.0.1/tcp/0"),
			libp2p.DisableRelay(),
		)
		if err != nil {
			fmt.Fprintf(os.Stderr, "host %d error: %v\n", i, err)
			os.Exit(1)
		}
		hosts[i] = h
		peerToID.Store(h.ID(), i)
	}

	// Attach unmodified GossipSub v1.1 + official RawTracer + per-node validator rate cap
	for i := 0; i < *nNodes; i++ {
		tr := &gossipTracer{
			nodeID:      i,
			start:       startTime,
			peerToID:    &peerToID,
			evCh:        evCh,
			deliverCnt:  &deliverCnt,
			dupCnt:      &dupCnt,
			rejectCnt:   &rejectCnt,
			reachMu:     &reachMu,
			reach20Map:  reach20Map,
			reachAllMap: reachAllMap,
			latSumNS:    &latSumNS,
			latCnt:      &latCnt,
		}
		ps, err := pubsub.NewGossipSub(
			ctx, hosts[i],
			pubsub.WithGossipSubParams(gsParams),
			pubsub.WithRawTracer(tr),
			pubsub.WithFloodPublish(false),
		)
		if err != nil {
			fmt.Fprintf(os.Stderr, "gossipsub %d error: %v\n", i, err)
			os.Exit(1)
		}
		// Official TopicValidator enforcing bounded per-node validation capacity K per 50ms window
		var vMu sync.Mutex
		var curWin int64 = -1
		curCnt := 0
		capK := *valCap
		_ = ps.RegisterTopicValidator(topicName, func(ctx context.Context, pid peer.ID, msg *pubsub.Message) pubsub.ValidationResult {
			w := time.Since(startTime).Nanoseconds() / (50 * 1e6)
			vMu.Lock()
			if w != curWin {
				curWin = w
				curCnt = 0
			}
			curCnt++
			ok := curCnt <= capK
			vMu.Unlock()
			if !ok {
				return pubsub.ValidationReject
			}
			return pubsub.ValidationAccept
		})

		tp, err := ps.Join(topicName)
		if err != nil {
			fmt.Fprintf(os.Stderr, "join %d error: %v\n", i, err)
			os.Exit(1)
		}
		sub, err := tp.Subscribe()
		if err != nil {
			fmt.Fprintf(os.Stderr, "sub %d error: %v\n", i, err)
			os.Exit(1)
		}
		topics[i] = tp
		subs[i] = sub
		// Drain subscription channel concurrently
		go func(s *pubsub.Subscription) {
			for {
				if _, err := s.Next(ctx); err != nil {
					return
				}
			}
		}(sub)
	}

	// Build initial connected P2P underlay (ring + random chords so GossipSub can form real D-mesh)
	initDeg := max(*dMesh+4, 8)
	if initDeg >= *nNodes {
		initDeg = *nNodes - 1
	}
	for i := 0; i < *nNodes; i++ {
		// Ring backbone for guaranteed connectivity
		nxt := (i + 1) % *nNodes
		_ = hosts[i].Connect(ctx, peer.AddrInfo{ID: hosts[nxt].ID(), Addrs: hosts[nxt].Addrs()})
		for k := 0; k < initDeg/2; k++ {
			j := rng.Intn(*nNodes)
			if j == i {
				continue
			}
			_ = hosts[i].Connect(ctx, peer.AddrInfo{ID: hosts[j].ID(), Addrs: hosts[j].Addrs()})
		}
	}

	// Let GossipSub v1.1 run 4 heartbeats (1.2s) to self-organize its D-mesh autonomously
	time.Sleep(1200 * time.Millisecond)

	// Reset counters cleanly after warmup mesh formation (keep shared startTime unchanged!)
	atomic.StoreInt64(&deliverCnt, 0)
	atomic.StoreInt64(&dupCnt, 0)
	atomic.StoreInt64(&rejectCnt, 0)
	atomic.StoreInt64(&latSumNS, 0)
	atomic.StoreInt64(&latCnt, 0)
	reachMu.Lock()
	clear(reach20Map)
	clear(reachAllMap)
	reachMu.Unlock()
	for len(evCh) > 0 {
		<-evCh
	}

	// Background connect-and-prune peer churn goroutine (genuine edge turnover!)
	if *churnSec > 0 && *churnSec < *durationSec {
		go func() {
			cRng := rand.New(rand.NewSource(*seed + 9911))
			ticker := time.NewTicker(time.Duration(*churnSec * float64(time.Second)))
			defer ticker.Stop()
			for {
				select {
				case <-ctx.Done():
					return
				case <-ticker.C:
					u := cRng.Intn(*nNodes)
					peersU := hosts[u].Network().Peers()
					if len(peersU) > 4 {
						dropP := peersU[cRng.Intn(len(peersU))]
						_ = hosts[u].Network().ClosePeer(dropP)
					}
					v := cRng.Intn(*nNodes)
					if u != v {
						_ = hosts[u].Connect(ctx, peer.AddrInfo{ID: hosts[v].ID(), Addrs: hosts[v].Addrs()})
					}
				}
			}
		}()
	}

	// External rate-locked Weibull publish loop: schedule exact arrival instants nextSend += waitDur
	// so Publish() execution latency never biases realized message counts across kappa!
	meanSec := *meanMS / 1000.0
	measureStart := time.Now()
	tEnd := measureStart.Add(time.Duration(*durationSec * float64(time.Second)))
	nextSend := measureStart
	var seq uint32 = 1
	for {
		waitSec := sampleWeibullSec(rng, *kappa, meanSec)
		nextSend = nextSend.Add(time.Duration(waitSec * 1e9))
		if !nextSend.Before(tEnd) {
			break
		}
		if sleepDur := time.Until(nextSend); sleepDur > 0 {
			time.Sleep(sleepDur)
		}
		origin := rng.Intn(*nNodes)
		payload := make([]byte, 32)
		binary.LittleEndian.PutUint32(payload[0:4], seq)
		binary.LittleEndian.PutUint64(payload[4:12], uint64(time.Since(startTime).Nanoseconds()))
		binary.LittleEndian.PutUint32(payload[12:16], uint32(origin))
		curSeq := seq
		seq++
		atomic.AddInt64(&pubCnt, 1)
		// Dispatch Publish asynchronously so sender clock is strictly decoupled from TCP backpressure
		go func(tp *pubsub.Topic, pl []byte, _ uint32) {
			_ = tp.Publish(ctx, pl)
		}(topics[origin], payload, curSeq)
	}

	// Brief drain for in-flight GossipSub forwards
	time.Sleep(250 * time.Millisecond)
	cancel()
	for _, h := range hosts {
		_ = h.Close()
	}

	// Flush captured autonomous GossipSub wire RPC events to CSV
	var wireCount int64
	if *outEvents != "" {
		f, err := os.Create(*outEvents)
		if err == nil {
			bw := bufio.NewWriterSize(f, 256*1024)
			for len(evCh) > 0 {
				ev := <-evCh
				fmt.Fprintf(bw, "%d,%d,%d\n", ev[0], ev[1], ev[2])
				wireCount++
			}
			bw.Flush()
			f.Close()
		}
	} else {
		wireCount = int64(len(evCh))
	}

	deliv := atomic.LoadInt64(&deliverCnt)
	dups := atomic.LoadInt64(&dupCnt)
	rejs := atomic.LoadInt64(&rejectCnt)
	pubs := atomic.LoadInt64(&pubCnt)
	lSum := atomic.LoadInt64(&latSumNS)
	lCnt := atomic.LoadInt64(&latCnt)

	reachMu.Lock()
	var sumAll, sum20 int
	for _, c := range reachAllMap {
		sumAll += c
	}
	for _, c := range reach20Map {
		sum20 += c
	}
	reachMu.Unlock()

	summary := RunSummary{
		NNodes:              *nNodes,
		DMesh:               *dMesh,
		Kappa:               *kappa,
		MeanMS:              *meanMS,
		ChurnSec:            *churnSec,
		DurationSec:         *durationSec,
		PublishedMsgs:       pubs,
		UniqueDeliveries:    deliv,
		DuplicateDeliveries: dups,
		RejectedMsgs:        rejs,
		WireRPCEvents:       wireCount,
		DupOverheadRatio:    float64(deliv+dups) / math.Max(float64(deliv), 1.0),
		RejectRate:          float64(rejs) / math.Max(float64(deliv+rejs), 1.0),
		MeanReachPerMsg:     float64(sumAll) / math.Max(float64(pubs), 1.0),
		MeanReachWithin20ms: float64(sum20) / math.Max(float64(pubs), 1.0),
		MeanLatencyMS:       (float64(lSum) / math.Max(float64(lCnt), 1.0)) / 1e6,
	}
	if *outSummary != "" {
		raw, _ := json.MarshalIndent(summary, "", "  ")
		_ = os.WriteFile(*outSummary, raw, 0644)
	}
	fmt.Printf("libp2p_done D=%d k=%.2f mu=%.1fms pubs=%d wire=%d dup_ratio=%.2f rej=%.3f reach20=%.2f lat=%.2fms\n",
		*dMesh, *kappa, *meanMS, pubs, wireCount, summary.DupOverheadRatio, summary.RejectRate, summary.MeanReachWithin20ms, summary.MeanLatencyMS)
}
