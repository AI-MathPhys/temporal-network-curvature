// Unmodified production go-libp2p GossipSub v1.1 capacity-sweep & synchronization harness.
//
// Runs N real encrypted TCP+Noise+Yamux libp2p hosts (N = 32, 64, 128, ...) running
// unmodified github.com/libp2p/go-libp2p-pubsub (GossipSub v1.1). Designed to run
// either on localhost or inside an isolated Linux network namespace with `tc netem`
// link delay and jitter.
//
// Implements five rate-locked, volume-matched traffic schedules over a fixed publisher
// population (bursty, poisson, regular, synchronized, staggered), Stage A exact
// offered-validation rank-tail logging (1 - L_recv(K)), and Stage B downstream metrics
// (rejection rate, median/p95 latency, deadline reach fraction, total delivery success,
// and useful deliveries per transmitted kilobyte).
package main

import (
	"context"
	"encoding/binary"
	"encoding/json"
	"flag"
	"fmt"
	"math"
	"math/rand"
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
)

type SchedEvent struct {
	TimeNS int64
	PubIdx int
}

type RunSummary struct {
	NNodes              int       `json:"n_nodes"`
	NPublishers         int       `json:"n_publishers"`
	DMesh               int       `json:"d_mesh"`
	Schedule            string    `json:"schedule"`
	ValCap              int       `json:"val_cap"`
	ValWindowMS         int       `json:"val_window_ms"`
	MeanMS              float64   `json:"mean_ms"`
	Kappa               float64   `json:"kappa"`
	PayloadBytes        int       `json:"payload_bytes"`
	DeadlineMS          float64   `json:"deadline_ms"`
	DurationSec         float64   `json:"duration_sec"`
	Seed                int64     `json:"seed"`
	PublishedMsgs       int64     `json:"published_msgs"`
	OfferedValidations  int64     `json:"offered_validations"`
	AcceptedValidations int64     `json:"accepted_validations"`
	RejectedValidations int64     `json:"rejected_validations"`
	UniqueDeliveries    int64     `json:"unique_deliveries"`
	DuplicateDeliveries int64     `json:"duplicate_deliveries"`
	WireRPCEvents       int64     `json:"wire_rpc_events"`
	WireRPCBytes        int64     `json:"wire_rpc_bytes"`
	ObservedAdmitRate   float64   `json:"observed_admit_rate"`
	RejectRate          float64   `json:"reject_rate"`
	StageATheoryAdmit   float64   `json:"stage_a_theory_admit_from_L_recv"`
	StageAAbsErr        float64   `json:"stage_a_admit_abs_err"`
	StageBFrozenAdmit   float64   `json:"stage_b_frozen_admit_from_L_pub"`
	DupOverheadRatio    float64   `json:"dup_overhead_ratio"`
	TotalDeliverySucc   float64   `json:"total_delivery_success"`
	FracReachedDeadline float64   `json:"frac_reached_deadline"`
	MeanReachPerMsg     float64   `json:"mean_reach_per_msg"`
	MeanLatencyMS       float64   `json:"mean_latency_ms"`
	MedianLatencyMS     float64   `json:"median_latency_ms"`
	P95LatencyMS        float64   `json:"p95_latency_ms"`
	UsefulDelivPerKB    float64   `json:"useful_deliveries_per_kb"`
	LPub                []float64 `json:"L_pub_1_to_16"`
	LRecv               []float64 `json:"L_recv_1_to_16"`
	PubMeanWindowLoad   float64   `json:"pub_mean_window_load"`
	RecvMeanWindowLoad  float64   `json:"recv_mean_window_load"`
	PubClockCV          float64   `json:"per_publisher_iet_cv"`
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

func computeRankTailSpectrum(counts []int, mMax int) []float64 {
	total := 0
	for _, c := range counts {
		if c > 0 {
			total += c
		}
	}
	out := make([]float64, mMax)
	if total == 0 {
		return out
	}
	for m := 1; m <= mMax; m++ {
		ex := 0
		for _, c := range counts {
			if c > m {
				ex += c - m
			}
		}
		out[m-1] = float64(ex) / float64(total)
	}
	return out
}

func generateSchedule(schedule string, nPub int, meanMS, kappa, durationSec float64, seed int64) ([]SchedEvent, float64) {
	rng := rand.New(rand.NewSource(seed + 424242))
	durNS := int64(durationSec * 1e9)
	periodMS := meanMS * float64(nPub)
	periodNS := int64(periodMS * 1e6)
	stepNS := int64(meanMS * 1e6)

	var evs []SchedEvent
	switch schedule {
	case "synchronized":
		// All nPub publishers fire with identical deterministic period = periodMS and ZERO phase offset
		startOffset := int64(10 * 1e6)
		for t := startOffset; t < durNS; t += periodNS {
			for p := 0; p < nPub; p++ {
				evs = append(evs, SchedEvent{TimeNS: t, PubIdx: p})
			}
		}
	case "staggered":
		// Exact same per-publisher deterministic period = periodMS, phases uniformly staggered by meanMS
		startOffset := int64(10 * 1e6)
		for t := startOffset; t < durNS; t += periodNS {
			for p := 0; p < nPub; p++ {
				tp := t + int64(p)*stepNS
				if tp < durNS {
					evs = append(evs, SchedEvent{TimeNS: tp, PubIdx: p})
				}
			}
		}
	case "regular":
		// Globally paced deterministic interval meanMS, cycling across publishers in random round-robin order
		startOffset := int64(10 * 1e6)
		perm := rng.Perm(nPub)
		idx := 0
		for t := startOffset; t < durNS; t += stepNS {
			if idx == nPub {
				perm = rng.Perm(nPub)
				idx = 0
			}
			evs = append(evs, SchedEvent{TimeNS: t, PubIdx: perm[idx]})
			idx++
		}
	case "poisson":
		// Independent Poisson process per publisher with mean = periodMS (aggregate mean = meanMS)
		meanSec := periodMS / 1000.0
		for p := 0; p < nPub; p++ {
			var t int64
			for {
				dt := int64(rng.ExpFloat64() * meanSec * 1e9)
				if dt < 1000 {
					dt = 1000
				}
				t += dt
				if t >= durNS {
					break
				}
				evs = append(evs, SchedEvent{TimeNS: t, PubIdx: p})
			}
		}
	case "bursty":
		// Rate-locked pooled Weibull(kappa, meanMS) bursts distributed across the fixed nPub publishers
		meanSec := meanMS / 1000.0
		var t int64
		for {
			dt := int64(sampleWeibullSec(rng, kappa, meanSec) * 1e9)
			t += dt
			if t >= durNS {
				break
			}
			evs = append(evs, SchedEvent{TimeNS: t, PubIdx: rng.Intn(nPub)})
		}
	default:
		fmt.Fprintf(os.Stderr, "unknown schedule: %s\n", schedule)
		os.Exit(2)
	}

	sort.SliceStable(evs, func(i, j int) bool {
		return evs[i].TimeNS < evs[j].TimeNS
	})

	// Compute exact empirical per-publisher IET CV (to verify synchronized == staggered == 0!)
	lastT := make([]int64, nPub)
	for i := range lastT {
		lastT[i] = -1
	}
	var ietSum, ietSq float64
	var ietCnt int
	for _, e := range evs {
		if lastT[e.PubIdx] >= 0 {
			dt := float64(e.TimeNS-lastT[e.PubIdx]) / 1e6
			ietSum += dt
			ietSq += dt * dt
			ietCnt++
		}
		lastT[e.PubIdx] = e.TimeNS
	}
	pubCV := 0.0
	if ietCnt > 1 {
		m := ietSum / float64(ietCnt)
		v := math.Max(0.0, ietSq/float64(ietCnt)-m*m)
		pubCV = math.Sqrt(v) / math.Max(m, 1e-12)
	}
	return evs, pubCV
}

type capTracer struct {
	nodeID      int
	start       time.Time
	deadlineNS  int64
	activeFlag  *int32
	deliverCnt  *int64
	dupCnt      *int64
	wireCnt     *int64
	wireBytes   *int64
	latMu       *sync.Mutex
	latenciesMS *[]float64
	reachMu     *sync.Mutex
	reachAll    map[uint32]int
	reachDead   map[uint32]int
}

var _ pubsub.RawTracer = (*capTracer)(nil)

func (t *capTracer) AddPeer(p peer.ID, proto protocol.ID)     {}
func (t *capTracer) RemovePeer(p peer.ID)                     {}
func (t *capTracer) Join(topic string)                        {}
func (t *capTracer) Leave(topic string)                       {}
func (t *capTracer) Graft(p peer.ID, topic string)            {}
func (t *capTracer) Prune(p peer.ID, topic string)            {}
func (t *capTracer) ValidateMessage(msg *pubsub.Message)      {}
func (t *capTracer) UndeliverableMessage(msg *pubsub.Message) {}
func (t *capTracer) ThrottlePeer(p peer.ID)                   {}
func (t *capTracer) DropRPC(rpc *pubsub.RPC, p peer.ID)       {}
func (t *capTracer) RecvRPC(rpc *pubsub.RPC)                  {}
func (t *capTracer) RejectMessage(msg *pubsub.Message, reason string) {}

func (t *capTracer) DeliverMessage(msg *pubsub.Message) {
	if atomic.LoadInt32(t.activeFlag) == 0 {
		return
	}
	if len(msg.Data) < 16 {
		return
	}
	origin := int(binary.LittleEndian.Uint32(msg.Data[12:16]))
	if origin == t.nodeID {
		return // exclude publisher self-delivery so reach counts remote peers 0..(N-1)
	}
	seq := binary.LittleEndian.Uint32(msg.Data[0:4])
	pubNS := int64(binary.LittleEndian.Uint64(msg.Data[4:12]))
	nowNS := time.Since(t.start).Nanoseconds()
	latNS := nowNS - pubNS
	if latNS < 0 {
		latNS = 0
	}
	atomic.AddInt64(t.deliverCnt, 1)
	t.latMu.Lock()
	*t.latenciesMS = append(*t.latenciesMS, float64(latNS)/1e6)
	t.latMu.Unlock()

	t.reachMu.Lock()
	t.reachAll[seq]++
	if latNS <= t.deadlineNS {
		t.reachDead[seq]++
	}
	t.reachMu.Unlock()
}

func (t *capTracer) DuplicateMessage(msg *pubsub.Message) {
	if atomic.LoadInt32(t.activeFlag) == 0 {
		return
	}
	atomic.AddInt64(t.dupCnt, 1)
}

func (t *capTracer) SendRPC(rpc *pubsub.RPC, p peer.ID) {
	if atomic.LoadInt32(t.activeFlag) == 0 || rpc == nil {
		return
	}
	if len(rpc.Publish) == 0 {
		return
	}
	var bytesSent int64
	for _, m := range rpc.Publish {
		bytesSent += int64(len(m.Data) + 48) // payload + protobuf/header framing overhead
	}
	atomic.AddInt64(t.wireCnt, int64(len(rpc.Publish)))
	atomic.AddInt64(t.wireBytes, bytesSent)
}

func main() {
	nNodes := flag.Int("n", 32, "number of libp2p GossipSub hosts")
	nPub := flag.Int("n-pub", 8, "number of fixed publisher nodes")
	dMesh := flag.Int("d-mesh", 4, "GossipSub target mesh degree D")
	schedule := flag.String("schedule", "bursty", "traffic schedule: bursty|poisson|regular|synchronized|staggered")
	valCap := flag.Int("val-cap", 2, "per-node validator capacity K per window (0 = unlimited)")
	valWinMS := flag.Int("val-win-ms", 50, "validator capacity window width in ms")
	meanMS := flag.Float64("mean-ms", 25.0, "network-wide mean inter-publish interval in ms")
	kappa := flag.Float64("kappa", 0.45, "Weibull shape for bursty schedule")
	payloadBytes := flag.Int("payload-bytes", 256, "message payload size in bytes")
	deadlineMS := flag.Float64("deadline-ms", 20.0, "prespecified delivery deadline in ms")
	durationSec := flag.Float64("duration", 6.0, "measurement duration in seconds")
	warmupMS := flag.Int("warmup-ms", 1600, "mesh warmup duration in ms")
	drainMS := flag.Int("drain-ms", 400, "post-publish drain duration in ms")
	seed := flag.Int64("seed", 42, "random seed")
	outSummary := flag.String("out-summary", "", "JSON output path for run summary")
	flag.Parse()

	if *nPub > *nNodes {
		*nPub = *nNodes
	}
	if *payloadBytes < 16 {
		*payloadBytes = 16
	}

	// Pre-generate deterministic publish schedule BEFORE launching network (Stage B zero leakage!)
	schedEvs, pubCV := generateSchedule(*schedule, *nPub, *meanMS, *kappa, *durationSec, *seed)
	winNS := int64(*valWinMS) * 1e6
	pubWinCountsMap := make(map[int64]int)
	for _, ev := range schedEvs {
		w := ev.TimeNS / winNS
		pubWinCountsMap[w]++
	}
	pubWinCounts := make([]int, 0, len(pubWinCountsMap))
	for _, c := range pubWinCountsMap {
		pubWinCounts = append(pubWinCounts, c)
	}
	lPub := computeRankTailSpectrum(pubWinCounts, 16)
	pubMeanLoad := float64(len(schedEvs)) / math.Max(float64(int64(*durationSec*1e9)/winNS), 1.0)

	ctx, cancel := context.WithCancel(context.Background())
	defer cancel()

	topoRng := rand.New(rand.NewSource(*seed))
	startTime := time.Now()
	var activeFlag int32 = 0
	var deliverCnt, dupCnt, wireCnt, wireBytes, pubCnt int64
	var offeredCnt, acceptedCnt, rejectedCnt int64
	var latMu, reachMu sync.Mutex
	latenciesMS := make([]float64, 0, len(schedEvs)*(*nNodes))
	reachAll := make(map[uint32]int)
	reachDead := make(map[uint32]int)

	// Per-node offered validation counts per window for Stage A exact L_recv(K) verification
	nodeWinMaps := make([]map[int64]int, *nNodes)
	nodeWinMus := make([]sync.Mutex, *nNodes)
	for i := 0; i < *nNodes; i++ {
		nodeWinMaps[i] = make(map[int64]int)
	}

	gsParams := pubsub.DefaultGossipSubParams()
	gsParams.D = *dMesh
	gsParams.Dlo = max(2, *dMesh-1)
	gsParams.Dhi = *dMesh + 2
	gsParams.Dlazy = *dMesh
	gsParams.HeartbeatInterval = 250 * time.Millisecond

	hosts := make([]host.Host, *nNodes)
	topics := make([]*pubsub.Topic, *nNodes)
	topicName := "tn-curvature-capacity-v1"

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
	}

	var measureStartNS int64
	capK := *valCap
	for i := 0; i < *nNodes; i++ {
		tr := &capTracer{
			nodeID:      i,
			start:       startTime,
			deadlineNS:  int64(*deadlineMS * 1e6),
			activeFlag:  &activeFlag,
			deliverCnt:  &deliverCnt,
			dupCnt:      &dupCnt,
			wireCnt:     &wireCnt,
			wireBytes:   &wireBytes,
			latMu:       &latMu,
			latenciesMS: &latenciesMS,
			reachMu:     &reachMu,
			reachAll:    reachAll,
			reachDead:   reachDead,
		}
		ps, err := pubsub.NewGossipSub(
			ctx, hosts[i],
			pubsub.WithGossipSubParams(gsParams),
			pubsub.WithRawTracer(tr),
			pubsub.WithFloodPublish(false),
			pubsub.WithValidateQueueSize(4096),
			pubsub.WithPeerOutboundQueueSize(4096),
		)
		if err != nil {
			fmt.Fprintf(os.Stderr, "gossipsub %d error: %v\n", i, err)
			os.Exit(1)
		}

		idxNode := i
		_ = ps.RegisterTopicValidator(topicName, func(ctx context.Context, pid peer.ID, msg *pubsub.Message) pubsub.ValidationResult {
			if atomic.LoadInt32(&activeFlag) == 0 {
				return pubsub.ValidationAccept
			}
			// Do not rate-limit the publisher's own local Publish call; measure receiver-side validation!
			if len(msg.Data) >= 16 {
				origin := int(binary.LittleEndian.Uint32(msg.Data[12:16]))
				if origin == idxNode {
					return pubsub.ValidationAccept
				}
			}
			nowRel := time.Since(startTime).Nanoseconds() - atomic.LoadInt64(&measureStartNS)
			if nowRel < 0 {
				nowRel = 0
			}
			w := nowRel / winNS
			nodeWinMus[idxNode].Lock()
			c := nodeWinMaps[idxNode][w] + 1
			nodeWinMaps[idxNode][w] = c
			nodeWinMus[idxNode].Unlock()

			atomic.AddInt64(&offeredCnt, 1)
			if capK > 0 && c > capK {
				atomic.AddInt64(&rejectedCnt, 1)
				return pubsub.ValidationReject
			}
			atomic.AddInt64(&acceptedCnt, 1)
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
		go func(s *pubsub.Subscription) {
			for {
				if _, err := s.Next(ctx); err != nil {
					return
				}
			}
		}(sub)
	}

	// Deterministic connected P2P underlay (ring + chords), matched across all schedules & capacities
	initDeg := max(*dMesh+4, 8)
	if initDeg >= *nNodes {
		initDeg = *nNodes - 1
	}
	var connWg sync.WaitGroup
	sem := make(chan struct{}, 32)
	for i := 0; i < *nNodes; i++ {
		neighbors := make([]int, 0, initDeg/2+1)
		neighbors = append(neighbors, (i+1)%*nNodes)
		for k := 0; k < initDeg/2; k++ {
			j := topoRng.Intn(*nNodes)
			if j != i {
				neighbors = append(neighbors, j)
			}
		}
		for _, j := range neighbors {
			connWg.Add(1)
			sem <- struct{}{}
			go func(u, v int) {
				defer connWg.Done()
				defer func() { <-sem }()
				_ = hosts[u].Connect(ctx, peer.AddrInfo{ID: hosts[v].ID(), Addrs: hosts[v].Addrs()})
			}(i, j)
		}
	}
	connWg.Wait()

	// Warmup for autonomous GossipSub v1.1 D-mesh formation
	time.Sleep(time.Duration(*warmupMS) * time.Millisecond)

	// Start measurement cleanly
	measureStart := time.Now()
	atomic.StoreInt64(&measureStartNS, time.Since(startTime).Nanoseconds())
	atomic.StoreInt32(&activeFlag, 1)

	// Fixed publisher subset evenly spaced around ring so publishers are identically situated across schedules
	pubNodeIDs := make([]int, *nPub)
	for p := 0; p < *nPub; p++ {
		pubNodeIDs[p] = (p * (*nNodes)) / (*nPub)
	}

	var seq uint32 = 1
	for _, ev := range schedEvs {
		targetTime := measureStart.Add(time.Duration(ev.TimeNS))
		if d := time.Until(targetTime); d > 0 {
			time.Sleep(d)
		}
		origin := pubNodeIDs[ev.PubIdx]
		payload := make([]byte, *payloadBytes)
		binary.LittleEndian.PutUint32(payload[0:4], seq)
		binary.LittleEndian.PutUint64(payload[4:12], uint64(time.Since(startTime).Nanoseconds()))
		binary.LittleEndian.PutUint32(payload[12:16], uint32(origin))
		seq++
		atomic.AddInt64(&pubCnt, 1)
		go func(tp *pubsub.Topic, pl []byte) {
			_ = tp.Publish(ctx, pl)
		}(topics[origin], payload)
	}

	time.Sleep(time.Duration(*drainMS) * time.Millisecond)
	atomic.StoreInt32(&activeFlag, 0)
	cancel()
	for _, h := range hosts {
		_ = h.Close()
	}

	// Aggregate exact receiver-window offered count spectrum L_recv(K)
	recvCounts := make([]int, 0, (*nNodes)*200)
	for i := 0; i < *nNodes; i++ {
		nodeWinMus[i].Lock()
		for _, c := range nodeWinMaps[i] {
			if c > 0 {
				recvCounts = append(recvCounts, c)
			}
		}
		nodeWinMus[i].Unlock()
	}
	lRecv := computeRankTailSpectrum(recvCounts, 16)
	totalRecvWins := float64(*nNodes) * math.Max(float64(int64(*durationSec*1e9)/winNS), 1.0)
	recvMeanLoad := float64(atomic.LoadInt64(&offeredCnt)) / math.Max(totalRecvWins, 1.0)

	off := atomic.LoadInt64(&offeredCnt)
	acc := atomic.LoadInt64(&acceptedCnt)
	rej := atomic.LoadInt64(&rejectedCnt)
	deliv := atomic.LoadInt64(&deliverCnt)
	dups := atomic.LoadInt64(&dupCnt)
	wCnt := atomic.LoadInt64(&wireCnt)
	wBytes := atomic.LoadInt64(&wireBytes)
	pubs := atomic.LoadInt64(&pubCnt)

	obsAdmit := float64(acc) / math.Max(float64(off), 1.0)
	rejRate := float64(rej) / math.Max(float64(off), 1.0)
	theoryAdmitRecv := 1.0
	frozenAdmitPub := 1.0
	if capK > 0 && capK <= len(lRecv) {
		theoryAdmitRecv = 1.0 - lRecv[capK-1]
		frozenAdmitPub = 1.0 - lPub[capK-1]
	}

	latMu.Lock()
	sort.Float64s(latenciesMS)
	meanLat, medLat, p95Lat := 0.0, 0.0, 0.0
	if len(latenciesMS) > 0 {
		var s float64
		for _, v := range latenciesMS {
			s += v
		}
		meanLat = s / float64(len(latenciesMS))
		medLat = latenciesMS[len(latenciesMS)/2]
		p95Idx := int(math.Floor(0.95 * float64(len(latenciesMS)-1)))
		p95Lat = latenciesMS[p95Idx]
	}
	latMu.Unlock()

	reachMu.Lock()
	var sumAll, sumDead int
	for _, c := range reachAll {
		sumAll += c
	}
	for _, c := range reachDead {
		sumDead += c
	}
	reachMu.Unlock()

	maxPeers := math.Max(float64(*nNodes-1), 1.0)
	meanReach := float64(sumAll) / math.Max(float64(pubs), 1.0)
	fracDead := (float64(sumDead) / math.Max(float64(pubs), 1.0)) / maxPeers
	totalSucc := float64(deliv) / math.Max(float64(pubs)*maxPeers, 1.0)
	usefulPerKB := float64(deliv) / math.Max(float64(wBytes)/1024.0, 1e-9)

	summary := RunSummary{
		NNodes:              *nNodes,
		NPublishers:         *nPub,
		DMesh:               *dMesh,
		Schedule:            *schedule,
		ValCap:              capK,
		ValWindowMS:         *valWinMS,
		MeanMS:              *meanMS,
		Kappa:               *kappa,
		PayloadBytes:        *payloadBytes,
		DeadlineMS:          *deadlineMS,
		DurationSec:         *durationSec,
		Seed:                *seed,
		PublishedMsgs:       pubs,
		OfferedValidations:  off,
		AcceptedValidations: acc,
		RejectedValidations: rej,
		UniqueDeliveries:    deliv,
		DuplicateDeliveries: dups,
		WireRPCEvents:       wCnt,
		WireRPCBytes:        wBytes,
		ObservedAdmitRate:   obsAdmit,
		RejectRate:          rejRate,
		StageATheoryAdmit:   theoryAdmitRecv,
		StageAAbsErr:        math.Abs(obsAdmit - theoryAdmitRecv),
		StageBFrozenAdmit:   frozenAdmitPub,
		DupOverheadRatio:    float64(deliv+dups) / math.Max(float64(deliv), 1.0),
		TotalDeliverySucc:   totalSucc,
		FracReachedDeadline: fracDead,
		MeanReachPerMsg:     meanReach,
		MeanLatencyMS:       meanLat,
		MedianLatencyMS:     medLat,
		P95LatencyMS:        p95Lat,
		UsefulDelivPerKB:    usefulPerKB,
		LPub:                lPub,
		LRecv:               lRecv,
		PubMeanWindowLoad:   pubMeanLoad,
		RecvMeanWindowLoad:  recvMeanLoad,
		PubClockCV:          pubCV,
	}

	if *outSummary != "" {
		raw, _ := json.MarshalIndent(summary, "", "  ")
		_ = os.WriteFile(*outSummary, raw, 0644)
	}
	fmt.Printf("cap_bench n=%d D=%d sched=%s K=%d pubs=%d off=%d rej=%.4f (1-Lrecv=%.4f err=%.2e, 1-Lpub=%.4f) succ=%.3f dead=%.3f medLat=%.2fms p95=%.2fms deliv/KB=%.2f\n",
		*nNodes, *dMesh, *schedule, capK, pubs, off, rejRate, 1.0-theoryAdmitRecv, summary.StageAAbsErr, 1.0-frozenAdmitPub, totalSucc, fracDead, medLat, p95Lat, usefulPerKB)
}
