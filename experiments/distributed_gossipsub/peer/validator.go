package main

import (
	"context"
	"encoding/binary"
	"sync"
	"sync/atomic"
	"time"

	"github.com/libp2p/go-libp2p/core/peer"
	pubsub "github.com/libp2p/go-libp2p-pubsub"
)

// CapacityValidator enforces a hard per-window validation cap K on a receiver peer
// while logging every offered arrival (both accepted and rejected) for exact L_recv(K).
type CapacityValidator struct {
	peerIdx    int
	siteIdx    int
	capK       int
	windowNS   int64
	t0NS       int64
	mu         sync.Mutex
	winCounts  map[int64]int
	offered    atomic.Int64
	accepted   atomic.Int64
	rejected   atomic.Int64
	delaySumNS map[int]int64 // pubIdx -> cumulative arrival delay (ns) for calibration
	delayCnt   map[int]int64
	recEvents  bool
	events     []EventLogRow
	expID      string
	runID      string
	condition  string
}

func NewCapacityValidator(
	peerIdx, siteIdx, capK int,
	windowMS int,
	t0NS int64,
	recEvents bool,
	expID, runID, condition string,
) *CapacityValidator {
	return &CapacityValidator{
		peerIdx:    peerIdx,
		siteIdx:    siteIdx,
		capK:       capK,
		windowNS:   int64(windowMS) * int64(time.Millisecond),
		t0NS:       t0NS,
		winCounts:  make(map[int64]int, 512),
		delaySumNS: make(map[int]int64, 32),
		delayCnt:   make(map[int]int64, 32),
		recEvents:  recEvents,
		expID:      expID,
		runID:      runID,
		condition:  condition,
	}
}

func (v *CapacityValidator) Validate(_ context.Context, _ peer.ID, msg *pubsub.Message) pubsub.ValidationResult {
	data := msg.GetData()
	if len(data) < 24 {
		return pubsub.ValidationAccept
	}
	msgID := binary.LittleEndian.Uint64(data[0:8])
	pubIdx := int(binary.LittleEndian.Uint32(data[8:12]))
	pubSite := int(binary.LittleEndian.Uint32(data[12:16]))
	pubTS := int64(binary.LittleEndian.Uint64(data[16:24]))

	// Do not rate-limit a publisher's own locally originated message
	if pubIdx == v.peerIdx {
		return pubsub.ValidationAccept
	}

	nowNS := time.Now().UnixNano()
	relNS := nowNS - v.t0NS
	win := relNS / v.windowNS
	delayNS := nowNS - pubTS
	if delayNS < 0 {
		delayNS = 0
	}

	v.offered.Add(1)
	v.mu.Lock()
	c := v.winCounts[win] + 1
	v.winCounts[win] = c
	v.delaySumNS[pubIdx] += delayNS
	v.delayCnt[pubIdx]++
	admit := (v.capK <= 0) || (c <= v.capK)
	if v.recEvents && len(v.events) < 2000 {
		evType := "admission"
		if !admit {
			evType = "rejection"
		}
		v.events = append(v.events, EventLogRow{
			ExperimentID: v.expID,
			RunID:        v.runID,
			Condition:    v.condition,
			Timestamp:    float64(relNS) / 1e9,
			SenderID:     peerLabel(pubIdx),
			ReceiverID:   peerLabel(v.peerIdx),
			EventType:    evType,
			MessageID:    msgLabel(msgID),
			Success:      admit,
			ResourceCost: float64(len(data)),
			Metadata: map[string]any{
				"window_idx":   win,
				"window_count": c,
				"delay_ms":     float64(delayNS) / 1e6,
				"pub_site":     pubSite,
				"rcv_site":     v.siteIdx,
			},
		})
	}
	v.mu.Unlock()

	if admit {
		v.accepted.Add(1)
		return pubsub.ValidationAccept
	}
	v.rejected.Add(1)
	return pubsub.ValidationReject
}

func (v *CapacityValidator) WindowCounts() []int {
	v.mu.Lock()
	defer v.mu.Unlock()
	out := make([]int, 0, len(v.winCounts))
	for _, c := range v.winCounts {
		if c > 0 {
			out = append(out, c)
		}
	}
	return out
}

func (v *CapacityValidator) MeanDelaysMS() map[int]float64 {
	v.mu.Lock()
	defer v.mu.Unlock()
	out := make(map[int]float64, len(v.delayCnt))
	for p, cnt := range v.delayCnt {
		if cnt > 0 {
			out[p] = (float64(v.delaySumNS[p]) / float64(cnt)) / 1e6
		}
	}
	return out
}
