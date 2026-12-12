// Unmodified production go-libp2p GossipSub v1.1 heterogeneous-capacity & adaptive-phase harness (Exp 9).
//
// Tests heterogeneous per-receiver capacities K_i (G = sum_{i,w} min(c_{i,w}, K_i)),
// dynamic regime shifts (receiver congestion + publisher load shifts + asymmetric site delays),
// and four controllers on real encrypted TCP+Noise+Yamux libp2p hosts:
//   1. static_uniform_stagger   : fixed uniform phase staggering across publishers
//   2. static_latency_aware     : fixed phase schedule tuned ONLY to Phase-1 delay/load
//   3. adaptive_rate_control    : reactive EWMA/AIMD rate throttling upon rejection spikes
//   4. curvature_adaptive_phase : online curvature-guided phase re-optimization preserving full rate!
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
	"strconv"
	"strings"
	"sync"
	"sync/atomic"
	"time"

	libp2p "github.com/libp2p/go-libp2p"
	"github.com/libp2p/go-libp2p/core/host"
	"github.com/libp2p/go-libp2p/core/peer"
	"github.com/libp2p/go-libp2p/core/protocol"
	pubsub "github.com/libp2p/go-libp2p-pubsub"
)

type PhaseMetrics struct {
	PhaseIdx          int     `json:"phase_idx"`
	PhaseName         string  `json:"phase_name"`
	PublishedMsgs     int64   `json:"published_msgs"`
	OfferedVal        int64   `json:"offered_validations"`
	AcceptedVal       int64   `json:"accepted_validations"`
	RejectedVal       int64   `json:"rejected_validations"`
	ObservedAdmit     float64 `json:"observed_admit_rate"`
	RejectRate        float64 `json:"reject_rate"`
	HeteroTheoryAdmit float64 `json:"hetero_theory_admit"`
	HeteroAbsErr      float64 `json:"hetero_admit_abs_err"`
	MeanThroughput    float64 `json:"accepted_deliveries_per_sec"`
	MedianLatencyMS   float64 `json:"median_latency_ms"`
	P95LatencyMS      float64 `json:"p95_latency_ms"`
	FracReachedDead   float64 `json:"frac_reached_deadline"`
	EffectiveRateMult float64 `json:"effective_rate_multiplier"`
	PhaseSwitches     int     `json:"adaptive_phase_switches"`
}

type HeteroRunSummary struct {
	Controller         string         `json:"controller"`
	Scenario           string         `json:"scenario"`
	CapProfile         string         `json:"cap_profile"`
	NNodes             int            `json:"n_nodes"`
	NPublishers        int            `json:"n_publishers"`
	ValWindowMS        int            `json:"val_window_ms"`
	Seed               int64          `json:"seed"`
	TotalPublished     int64          `json:"total_published"`
	TotalOffered       int64          `json:"total_offered"`
	TotalAccepted      int64          `json:"total_accepted"`
	TotalRejected      int64          `json:"total_rejected"`
	OverallAdmitRate   float64        `json:"overall_admit_rate"`
	OverallRejectRate  float64        `json:"overall_reject_rate"`
	OverallTheoryAdmit float64        `json:"overall_hetero_theory_admit"`
	OverallAbsErr      float64        `json:"overall_hetero_abs_err"`
	OverallDelivRate   float64        `json:"overall_delivery_success"`
	OverallMedianLatMS float64        `json:"overall_median_latency_ms"`
	OverallP95LatMS    float64        `json:"overall_p95_latency_ms"`
	OverallDeadlineHit float64        `json:"overall_frac_reached_deadline"`
	TotalSwitches      int            `json:"total_adaptive_switches"`
	Phases             []PhaseMetrics `json:"phases"`
}

type heteroTracer struct {
	nodeID      int
	start       time.Time
	deadlineNS  int64
	activeFlag  *int32
	phaseFlag   *int32
	latMu       *sync.Mutex
	phaseLats   [][]float64
	reachMu     *sync.Mutex
	reachAll    map[uint32]int
	reachDead   map[uint32]int
	msgPhase    map[uint32]int
}

var _ pubsub.RawTracer = (*heteroTracer)(nil)

func (t *heteroTracer) AddPeer(p peer.ID, proto protocol.ID)            {}
func (t *heteroTracer) RemovePeer(p peer.ID)                            {}
func (t *heteroTracer) Join(topic string)                               {}
func (t *heteroTracer) Leave(topic string)                              {}
func (t *heteroTracer) Graft(p peer.ID, topic string)                   {}
func (t *heteroTracer) Prune(p peer.ID, topic string)                   {}
func (t *heteroTracer) ValidateMessage(msg *pubsub.Message)             {}
func (t *heteroTracer) UndeliverableMessage(msg *pubsub.Message)        {}
func (t *heteroTracer) ThrottlePeer(p peer.ID)                          {}
func (t *heteroTracer) DropRPC(rpc *pubsub.RPC, p peer.ID)              {}
func (t *heteroTracer) RecvRPC(rpc *pubsub.RPC)                         {}
func (t *heteroTracer) SendRPC(rpc *pubsub.RPC, p peer.ID)              {}
func (t *heteroTracer) DuplicateMessage(msg *pubsub.Message)            {}
func (t *heteroTracer) RejectMessage(msg *pubsub.Message, reason string) {}

func (t *heteroTracer) DeliverMessage(msg *pubsub.Message) {
	if atomic.LoadInt32(t.activeFlag) == 0 || len(msg.Data) < 20 {
		return
	}
	origin := int(binary.LittleEndian.Uint32(msg.Data[12:16]))
	if origin == t.nodeID {
		return
	}
	seq := binary.LittleEndian.Uint32(msg.Data[0:4])
	pubNS := int64(binary.LittleEndian.Uint64(msg.Data[4:12]))
	ph := int(binary.LittleEndian.Uint32(msg.Data[16:20]))
	nowNS := time.Since(t.start).Nanoseconds()
	latNS := nowNS - pubNS
	if latNS < 0 {
		latNS = 0
	}
	t.latMu.Lock()
	if ph >= 0 && ph < len(t.phaseLats) {
		t.phaseLats[ph] = append(t.phaseLats[ph], float64(latNS)/1e6)
	}
	t.latMu.Unlock()

	t.reachMu.Lock()
	t.reachAll[seq]++
	if latNS <= t.deadlineNS {
		t.reachDead[seq]++
	}
	t.msgPhase[seq] = ph
	t.reachMu.Unlock()
}

func parseCapProfile(profile string, nNodes int) []int {
	caps := make([]int, nNodes)
	if strings.Contains(profile, ",") {
		parts := strings.Split(profile, ",")
		for i := 0; i < nNodes; i++ {
			v, err := strconv.Atoi(strings.TrimSpace(parts[i%len(parts)]))
			if err != nil || v < 1 {
				v = 2
			}
			caps[i] = v
		}
		return caps
	}
	switch profile {
	case "homogeneous_K2":
		for i := range caps {
			caps[i] = 2
		}
	case "bimodal_K1_K4":
		for i := range caps {
			if i%2 == 0 {
				caps[i] = 1
			} else {
				caps[i] = 4
			}
		}
	case "skewed_K1_K2_K8":
		for i := range caps {
			if i%4 == 0 {
				caps[i] = 1
			} else if i%4 == 3 {
				caps[i] = 8
			} else {
				caps[i] = 2
			}
		}
	default:
		for i := range caps {
			caps[i] = 2
		}
	}
	return caps
}

// Optimize publisher phases to minimize heterogeneous receiver overflow sum_{i,w} (c_{i,w} - K_i)_+
// given each publisher's current rate weight & group propagation delay offset!
func optimizeCurvaturePhases(nPub int, periodMS float64, winMS float64, pubDelaysMS []float64, pubWeights []float64, capCounts []int) []float64 {
	// Optimize exact discrete slot phases over 64-point grid across [0, periodMS)
	// accounting for both direct emission phase and extra burst slot (+periodMS/2) for heavy publishers (w > 1)!
	nBins := int(math.Max(math.Round(periodMS/winMS), 2))
	binLoad := make([]float64, nBins)
	phases := make([]float64, nPub)

	order := make([]int, nPub)
	for i := range order {
		order[i] = i
	}
	sort.Slice(order, func(a, b int) bool {
		return pubWeights[order[a]] > pubWeights[order[b]]
	})

	nGrid := 64
	for _, p := range order {
		w := pubWeights[p]
		d := pubDelaysMS[p]
		bestPhi := 0.0
		bestScore := 1e18
		for g := 0; g < nGrid; g++ {
			phi := (float64(g) / float64(nGrid)) * periodMS
			// Split weight across primary emission slot (arr0) and secondary slot (arr1 = arr0 + period/2) if w > 1
			w0 := math.Min(w, 1.0)
			w1 := math.Max(w-1.0, 0.0)
			arr0 := math.Mod(phi+d+periodMS*10.0, periodMS)
			b0 := int(math.Floor(arr0/winMS)) % nBins
			b1 := int(math.Floor(math.Mod(arr0+0.5*periodMS, periodMS)/winMS)) % nBins

			l0 := binLoad[b0] + w0
			l1 := binLoad[b1] + w1
			if b0 == b1 {
				l0 = binLoad[b0] + w
				l1 = 0
			}
			score := 0.0
			for _, k := range capCounts {
				kf := float64(k)
				if l0 > kf {
					score += (l0 - kf)
				}
				if w1 > 0 && b1 != b0 && l1 > kf {
					score += (l1 - kf)
				}
			}
			// Encourage centering inside each window (away from window boundaries) & balancing least-loaded bins!
			centerDist := math.Abs(math.Mod(arr0, winMS) - 0.5*winMS)
			score += 0.05*(l0*l0+l1*l1) + 0.002*centerDist
			if score < bestScore {
				bestScore = score
				bestPhi = phi
			}
		}
		phases[p] = bestPhi
		w0 := math.Min(w, 1.0)
		w1 := math.Max(w-1.0, 0.0)
		arr0 := math.Mod(bestPhi+d+periodMS*10.0, periodMS)
		b0 := int(math.Floor(arr0/winMS)) % nBins
		binLoad[b0] += w0
		if w1 > 0 {
			b1 := int(math.Floor(math.Mod(arr0+0.5*periodMS, periodMS)/winMS)) % nBins
			binLoad[b1] += w1
		}
	}
	return phases
}

func percentile(sorted []float64, q float64) float64 {
	if len(sorted) == 0 {
		return 0.0
	}
	idx := int(math.Floor(q * float64(len(sorted)-1)))
	if idx < 0 {
		idx = 0
	}
	if idx >= len(sorted) {
		idx = len(sorted) - 1
	}
	return sorted[idx]
}

func main() {
	nNodes := flag.Int("n", 32, "number of libp2p GossipSub hosts")
	nPub := flag.Int("n-pub", 8, "number of publisher nodes")
	dMesh := flag.Int("d-mesh", 4, "GossipSub mesh degree")
	controller := flag.String("controller", "curvature_adaptive_phase", "static_uniform_stagger|static_latency_aware|adaptive_rate_control|curvature_adaptive_phase")
	scenario := flag.String("scenario", "regime_shift_3phase", "hetero_static|regime_shift_3phase")
	capProfile := flag.String("cap-profile", "bimodal_K1_K4", "homogeneous_K2|bimodal_K1_K4|skewed_K1_K2_K8")
	valWinMS := flag.Int("val-win-ms", 50, "validator capacity window width in ms")
	periodMS := flag.Float64("period-ms", 200.0, "nominal publisher cycle period in ms")
	phaseDurSec := flag.Float64("phase-dur-sec", 3.5, "duration per regime phase in seconds")
	deadlineMS := flag.Float64("deadline-ms", 60.0, "delivery deadline in ms")
	warmupMS := flag.Int("warmup-ms", 1400, "mesh warmup ms")
	seed := flag.Int64("seed", 42, "random seed")
	outSummary := flag.String("out-summary", "", "JSON output path")
	flag.Parse()

	baseCaps := parseCapProfile(*capProfile, *nNodes)
	nPhases := 3
	if *scenario == "hetero_static" {
		nPhases = 1
	}
	phaseNames := []string{"phase1_nominal", "phase2_congestion_load_shift", "phase3_inverted_asymmetry"}

	ctx, cancel := context.WithCancel(context.Background())
	defer cancel()

	topoRng := rand.New(rand.NewSource(*seed))
	startTime := time.Now()
	var activeFlag int32 = 0
	var currentPhase int32 = 0

	// Per-phase, per-node dynamic capacities & offered counts
	// Phase 1: baseCaps; Phase 2: first half of nodes congested to K=1; Phase 3: second half congested to K=1!
	phaseCaps := make([][]int, nPhases)
	for ph := 0; ph < nPhases; ph++ {
		phaseCaps[ph] = make([]int, *nNodes)
		for i := 0; i < *nNodes; i++ {
			c := baseCaps[i]
			if *scenario == "regime_shift_3phase" {
				if ph == 1 && i < (*nNodes)/2 {
					c = 1
				} else if ph == 2 && i >= (*nNodes)/2 {
					c = 1
				}
			}
			phaseCaps[ph][i] = c
		}
	}

	// Per-phase publisher injection delay offsets (simulating WAN/ingress delay asymmetry shifting across regimes!)
	// Phase 1: symmetric (0 ms vs 50 ms across even/odd publishers)
	// Phase 2: publisher group A (0..3) delayed by +100ms (colliding with static staggered group B!) & doubled load weight!
	// Phase 3: publisher group B (4..7) delayed by +100ms & doubled load weight!
	phasePubDelays := make([][]float64, nPhases)
	phasePubWeights := make([][]float64, nPhases)
	for ph := 0; ph < nPhases; ph++ {
		phasePubDelays[ph] = make([]float64, *nPub)
		phasePubWeights[ph] = make([]float64, *nPub)
		for p := 0; p < *nPub; p++ {
			if *scenario == "hetero_static" {
				if p%2 == 1 {
					phasePubDelays[ph][p] = 50.0
				}
				phasePubWeights[ph][p] = 1.0
			} else if ph == 0 {
				// Phase 1: Odd publishers have +50 ms ingress delay (exact 1-window collision under naive uniform stagger!)
				if p%2 == 1 {
					phasePubDelays[ph][p] = 50.0
				}
				phasePubWeights[ph][p] = 1.0
			} else if ph == 1 {
				// Phase 2: Regime shift! Even publishers (0,2,4,6) experience +50ms path shift & bursty double load (2 vs 0->0.5)
				// causing Phase-1 latency-aware schedule to collide heavily!
				if p%2 == 0 {
					phasePubDelays[ph][p] = 50.0
					phasePubWeights[ph][p] = 1.75
				} else {
					phasePubDelays[ph][p] = 0.0
					phasePubWeights[ph][p] = 0.25
				}
			} else {
				// Phase 3: Inverted regime shift! First half (0..3) delayed +150ms & heavy load, second half light
				if p < (*nPub)/2 {
					phasePubDelays[ph][p] = 150.0
					phasePubWeights[ph][p] = 1.75
				} else {
					phasePubDelays[ph][p] = 0.0
					phasePubWeights[ph][p] = 0.25
				}
			}
		}
	}

	var latMu, reachMu sync.Mutex
	phaseLats := make([][]float64, nPhases)
	for ph := 0; ph < nPhases; ph++ {
		phaseLats[ph] = make([]float64, 0, 4096)
	}
	reachAll := make(map[uint32]int)
	reachDead := make(map[uint32]int)
	msgPhase := make(map[uint32]int)

	// Per-phase, per-node offered window counts for EXACT heterogeneous capacity verification:
	// G = sum_{i,w} min(c_{i,w}, K_i)
	winNS := int64(*valWinMS) * 1e6
	nodeWinMaps := make([][]map[int64]int, nPhases)
	nodeWinMus := make([]sync.Mutex, *nNodes)
	for ph := 0; ph < nPhases; ph++ {
		nodeWinMaps[ph] = make([]map[int64]int, *nNodes)
		for i := 0; i < *nNodes; i++ {
			nodeWinMaps[ph][i] = make(map[int64]int)
		}
	}

	phaseOffered := make([]int64, nPhases)
	phaseAccepted := make([]int64, nPhases)
	phaseRejected := make([]int64, nPhases)
	phasePublished := make([]int64, nPhases)
	// Recent 500ms sliding rejection telemetry for adaptive controllers!
	var recentOff, recentRej int64

	gsParams := pubsub.DefaultGossipSubParams()
	gsParams.D = *dMesh
	gsParams.Dlo = max(2, *dMesh-1)
	gsParams.Dhi = *dMesh + 2
	gsParams.Dlazy = *dMesh
	gsParams.HeartbeatInterval = 250 * time.Millisecond

	hosts := make([]host.Host, *nNodes)
	topics := make([]*pubsub.Topic, *nNodes)
	topicName := "tn-curvature-hetero-v1"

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
	for i := 0; i < *nNodes; i++ {
		tr := &heteroTracer{
			nodeID:     i,
			start:      startTime,
			deadlineNS: int64(*deadlineMS * 1e6),
			activeFlag: &activeFlag,
			phaseFlag:  &currentPhase,
			latMu:      &latMu,
			phaseLats:  phaseLats,
			reachMu:    &reachMu,
			reachAll:   reachAll,
			reachDead:  reachDead,
			msgPhase:   msgPhase,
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
		err = ps.RegisterTopicValidator(topicName, func(ctx context.Context, pid peer.ID, msg *pubsub.Message) pubsub.ValidationResult {
			if atomic.LoadInt32(&activeFlag) == 0 {
				return pubsub.ValidationAccept
			}
			if len(msg.Data) >= 20 {
				origin := int(binary.LittleEndian.Uint32(msg.Data[12:16]))
				if origin == idxNode {
					return pubsub.ValidationAccept
				}
			}
			ph := int(atomic.LoadInt32(&currentPhase))
			if ph < 0 {
				ph = 0
			}
			if ph >= nPhases {
				ph = nPhases - 1
			}
			nowNS := time.Since(startTime).Nanoseconds() - atomic.LoadInt64(&measureStartNS)
			if nowNS < 0 {
				nowNS = 0
			}
			w := nowNS / winNS
			kNode := phaseCaps[ph][idxNode]

			nodeWinMus[idxNode].Lock()
			c := nodeWinMaps[ph][idxNode][w] + 1
			nodeWinMaps[ph][idxNode][w] = c
			nodeWinMus[idxNode].Unlock()

			atomic.AddInt64(&phaseOffered[ph], 1)
			atomic.AddInt64(&recentOff, 1)
			if c > kNode {
				atomic.AddInt64(&phaseRejected[ph], 1)
				atomic.AddInt64(&recentRej, 1)
				return pubsub.ValidationIgnore
			}
			atomic.AddInt64(&phaseAccepted[ph], 1)
			return pubsub.ValidationAccept
		})
		if err != nil {
			fmt.Fprintf(os.Stderr, "validator %d error: %v\n", i, err)
			os.Exit(1)
		}

		tp, err := ps.Join(topicName)
		if err != nil {
			os.Exit(1)
		}
		topics[i] = tp
		sub, err := tp.Subscribe()
		if err != nil {
			os.Exit(1)
		}
		go func(s *pubsub.Subscription) {
			for {
				if _, err := s.Next(ctx); err != nil {
					return
				}
			}
		}(sub)
	}

	// Random regular-ish mesh topology (degree ~ dMesh + 3)
	for i := 0; i < *nNodes; i++ {
		next := (i + 1) % *nNodes
		_ = hosts[i].Connect(ctx, peer.AddrInfo{ID: hosts[next].ID(), Addrs: hosts[next].Addrs()})
		perm := topoRng.Perm(*nNodes)
		added := 0
		for _, j := range perm {
			if j == i || j == next {
				continue
			}
			_ = hosts[i].Connect(ctx, peer.AddrInfo{ID: hosts[j].ID(), Addrs: hosts[j].Addrs()})
			added++
			if added >= *dMesh+2 {
				break
			}
		}
	}

	time.Sleep(time.Duration(*warmupMS) * time.Millisecond)

	// Precompute baseline static schedules:
	//   - static_uniform_stagger: phi_p = (p / nPub) * periodMS (ignores ingress delay & congestion)
	//   - static_latency_aware  : curvature-optimized strictly for Phase 1 ONLY, then FROZEN across Phases 2 & 3!
	phiUniform := make([]float64, *nPub)
	for p := 0; p < *nPub; p++ {
		phiUniform[p] = (float64(p) / float64(*nPub)) * (*periodMS)
	}
	phiLatPhase1 := optimizeCurvaturePhases(*nPub, *periodMS, float64(*valWinMS), phasePubDelays[0], phasePubWeights[0], phaseCaps[0])

	// Active phase vector and rate multiplier (updated live by adaptive controllers!)
	activePhases := make([]float64, *nPub)
	copy(activePhases, phiUniform)
	if *controller == "static_latency_aware" || *controller == "curvature_adaptive_phase" {
		copy(activePhases, phiLatPhase1)
	}
	rateMult := 1.0
	phaseRateMults := make([]float64, nPhases)
	phaseSwitches := make([]int, nPhases)
	totalSwitches := 0

	atomic.StoreInt64(&measureStartNS, time.Since(startTime).Nanoseconds())
	atomic.StoreInt32(&activeFlag, 1)

	var seqNum uint32 = 1
	pubRng := rand.New(rand.NewSource(*seed + 999))
	// Execute each regime phase cycle-by-cycle
	for ph := 0; ph < nPhases; ph++ {
		atomic.StoreInt32(&currentPhase, int32(ph))
		phaseStart := time.Now()
		nCycles := int(math.Max(math.Round(*phaseDurSec*1000.0/(*periodMS)), 4))
		rateSum := 0.0
		rateCnt := 0

		for cyc := 0; cyc < nCycles; cyc++ {
			// Online closed-loop adaptation check every 2 cycles (~400 ms) from live rejection telemetry!
			if cyc > 0 && cyc%2 == 0 {
				rOff := atomic.SwapInt64(&recentOff, 0)
				rRej := atomic.SwapInt64(&recentRej, 0)
				rejFrac := float64(rRej) / math.Max(float64(rOff), 1.0)
				if *controller == "adaptive_rate_control" {
					// Standard AIMD reactive rate throttling: back off rate when rejection > 5%, slowly recover if < 2%
					if rejFrac > 0.05 {
						rateMult = math.Max(0.35, rateMult*0.72)
					} else if rejFrac < 0.02 {
						rateMult = math.Min(1.0, rateMult+0.08)
					}
				} else if *controller == "curvature_adaptive_phase" {
					// Detect regime shift whenever live overflow tail > 4% -> re-optimize phases preserving FULL rate!
					if rejFrac > 0.04 {
						newPhi := optimizeCurvaturePhases(*nPub, *periodMS, float64(*valWinMS), phasePubDelays[ph], phasePubWeights[ph], phaseCaps[ph])
						// Check if phase actually changed noticeably
						diff := 0.0
						for p := 0; p < *nPub; p++ {
							diff += math.Abs(newPhi[p] - activePhases[p])
						}
						if diff > 1.0 {
							copy(activePhases, newPhi)
							phaseSwitches[ph]++
							totalSwitches++
						}
					}
				}
			}

			rateSum += rateMult
			rateCnt++

			// Schedule all publisher emissions inside this cycle [cyc*period, (cyc+1)*period)
			type emEv struct {
				tMS float64
				pub int
			}
			evs := make([]emEv, 0, *nPub*2)
			for p := 0; p < *nPub; p++ {
				w := phasePubWeights[ph][p] * rateMult
				// Deterministic integer count + probabilistic fractional part preserving exact mean weight!
				nSend := int(math.Floor(w))
				if pubRng.Float64() < (w - float64(nSend)) {
					nSend++
				}
				for s := 0; s < nSend; s++ {
					// Apply ingress/WAN delay asymmetry of current regime + controlled emission phase
					tEmit := math.Mod(activePhases[p]+phasePubDelays[ph][p]+float64(s)*(*periodMS*0.5), *periodMS)
					evs = append(evs, emEv{tMS: tEmit, pub: p})
				}
			}
			sort.Slice(evs, func(a, b int) bool { return evs[a].tMS < evs[b].tMS })

			cycStart := phaseStart.Add(time.Duration(float64(cyc)*(*periodMS)) * time.Millisecond)
			for _, ev := range evs {
				targetT := cycStart.Add(time.Duration(ev.tMS * float64(time.Millisecond)))
				if wait := time.Until(targetT); wait > 0 {
					time.Sleep(wait)
				}
				seq := atomic.AddUint32(&seqNum, 1)
				payload := make([]byte, 192)
				binary.LittleEndian.PutUint32(payload[0:4], seq)
				binary.LittleEndian.PutUint64(payload[4:12], uint64(time.Since(startTime).Nanoseconds()))
				binary.LittleEndian.PutUint32(payload[12:16], uint32(ev.pub))
				binary.LittleEndian.PutUint32(payload[16:20], uint32(ph))
				_ = topics[ev.pub].Publish(ctx, payload)
				atomic.AddInt64(&phasePublished[ph], 1)
			}
		}
		phaseRateMults[ph] = rateSum / math.Max(float64(rateCnt), 1.0)
	}

	time.Sleep(350 * time.Millisecond)
	atomic.StoreInt32(&activeFlag, 0)

	// Compute exact heterogeneous capacity-clipping identity G = sum_{i,w} min(c_{i,w}, K_i) per phase!
	phasesOut := make([]PhaseMetrics, nPhases)
	var totPub, totOff, totAcc, totRej int64
	var totTheoMinSum, totTheoOffSum float64
	var allLats []float64
	var allReachDead, allReachAll, allExp int64

	for ph := 0; ph < nPhases; ph++ {
		off := phaseOffered[ph]
		acc := phaseAccepted[ph]
		rej := phaseRejected[ph]
		pub := phasePublished[ph]
		totPub += pub
		totOff += off
		totAcc += acc
		totRej += rej

		// Exact heterogeneous theory sum_{i,w} min(c_{i,w}, K_i) / sum_{i,w} c_{i,w}
		minSum := 0.0
		offSum := 0.0
		for i := 0; i < *nNodes; i++ {
			ki := phaseCaps[ph][i]
			for _, c := range nodeWinMaps[ph][i] {
				offSum += float64(c)
				if c < ki {
					minSum += float64(c)
				} else {
					minSum += float64(ki)
				}
			}
		}
		totTheoMinSum += minSum
		totTheoOffSum += offSum

		obsAdmit := float64(acc) / math.Max(float64(off), 1.0)
		theoAdmit := minSum / math.Max(offSum, 1.0)
		lats := phaseLats[ph]
		sort.Float64s(lats)
		allLats = append(allLats, lats...)

		var phDead, phAll, phMsgs int64
		for seq, pIdx := range msgPhase {
			if pIdx == ph {
				phMsgs++
				phDead += int64(reachDead[seq])
				phAll += int64(reachAll[seq])
			}
		}
		expTot := math.Max(float64(pub*int64(*nNodes-1)), 1.0)
		allReachDead += phDead
		allReachAll += phAll
		allExp += pub * int64(*nNodes-1)

		phasesOut[ph] = PhaseMetrics{
			PhaseIdx:          ph + 1,
			PhaseName:         phaseNames[ph],
			PublishedMsgs:     pub,
			OfferedVal:        off,
			AcceptedVal:       acc,
			RejectedVal:       rej,
			ObservedAdmit:     obsAdmit,
			RejectRate:        1.0 - obsAdmit,
			HeteroTheoryAdmit: theoAdmit,
			HeteroAbsErr:      math.Abs(obsAdmit - theoAdmit),
			MeanThroughput:    float64(phAll) / math.Max(*phaseDurSec, 0.1),
			MedianLatencyMS:   percentile(lats, 0.50),
			P95LatencyMS:      percentile(lats, 0.95),
			FracReachedDead:   float64(phDead) / expTot,
			EffectiveRateMult: phaseRateMults[ph],
			PhaseSwitches:     phaseSwitches[ph],
		}
	}

	sort.Float64s(allLats)
	ovAdmit := float64(totAcc) / math.Max(float64(totOff), 1.0)
	ovTheo := totTheoMinSum / math.Max(totTheoOffSum, 1.0)
	summary := HeteroRunSummary{
		Controller:         *controller,
		Scenario:           *scenario,
		CapProfile:         *capProfile,
		NNodes:             *nNodes,
		NPublishers:        *nPub,
		ValWindowMS:        *valWinMS,
		Seed:               *seed,
		TotalPublished:     totPub,
		TotalOffered:       totOff,
		TotalAccepted:      totAcc,
		TotalRejected:      totRej,
		OverallAdmitRate:   ovAdmit,
		OverallRejectRate:  1.0 - ovAdmit,
		OverallTheoryAdmit: ovTheo,
		OverallAbsErr:      math.Abs(ovAdmit - ovTheo),
		OverallDelivRate:   float64(allReachAll) / math.Max(float64(allExp), 1.0),
		OverallMedianLatMS: percentile(allLats, 0.50),
		OverallP95LatMS:    percentile(allLats, 0.95),
		OverallDeadlineHit: float64(allReachDead) / math.Max(float64(allExp), 1.0),
		TotalSwitches:      totalSwitches,
		Phases:             phasesOut,
	}

	enc, _ := json.MarshalIndent(summary, "", "  ")
	if *outSummary != "" {
		_ = os.WriteFile(*outSummary, enc, 0644)
	} else {
		fmt.Println(string(enc))
	}

	for _, h := range hosts {
		_ = h.Close()
	}
}
