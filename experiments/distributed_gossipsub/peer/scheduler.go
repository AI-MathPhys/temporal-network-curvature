package main

import (
	"encoding/json"
	"math"
	"math/rand"
	"os"
	"sort"
)

type SchedEvent struct {
	TimeNS int64
	PubIdx int
}

func sampleWeibullSec(rng *rand.Rand, kappa, meanSec float64) float64 {
	u := rng.Float64()
	if u < 1e-12 {
		u = 1e-12
	}
	scale := meanSec / math.Gamma(1.0+1.0/kappa)
	t := scale * math.Pow(-math.Log(u), 1.0/kappa)
	if t > 20.0*meanSec {
		t = 20.0 * meanSec
	}
	return t
}

func loadPhasesMS(path string, nPub int) ([]float64, error) {
	raw, err := os.ReadFile(path)
	if err != nil {
		return nil, err
	}
	var payload struct {
		PhasesMS []float64 `json:"phases_ms"`
	}
	if err := json.Unmarshal(raw, &payload); err == nil && len(payload.PhasesMS) >= nPub {
		return payload.PhasesMS[:nPub], nil
	}
	var arr []float64
	if err := json.Unmarshal(raw, &arr); err != nil {
		return nil, err
	}
	return arr, nil
}

// generatePublicationSchedule generates rate-locked, volume-matched publication times
// for all nPub publishers across the five experimental policies:
//   - bursty: Weibull(kappa=0.50) inter-event intervals rescaled to match exact nominal count
//   - regular: periodic publishers with random initial phase offsets
//   - synchronized: periodic publishers aligned at phi_u = 0
//   - staggered: periodic publishers uniformly spaced at phi_u = u * T / P (source-side only)
//   - curvature_guided: periodic publishers using calibration-optimized phases phi*_u
func generatePublicationSchedule(
	schedule string,
	nPub int,
	periodMS float64,
	durationSec float64,
	seed int64,
	customPhasesMS []float64,
) ([]SchedEvent, float64) {
	rng := rand.New(rand.NewSource(seed + 135791))
	periodSec := periodMS / 1000.0
	nPerPub := int(math.Floor(durationSec / periodSec))
	if nPerPub < 1 {
		nPerPub = 1
	}

	events := make([]SchedEvent, 0, nPub*nPerPub)
	var allIET []float64

	switch schedule {
	case "bursty":
		// Exact volume-matched bursty renewal intervals (kappa=0.50)
		for p := 0; p < nPub; p++ {
			iets := make([]float64, nPerPub)
			sum := 0.0
			for k := 0; k < nPerPub; k++ {
				dt := sampleWeibullSec(rng, 0.50, periodSec)
				iets[k] = dt
				sum += dt
			}
			// Rescale so every publisher fits cleanly inside [0, durationSec) with exact count nPerPub
			targetSpan := durationSec * 0.96
			scale := targetSpan / math.Max(sum, 1e-6)
			t := rng.Float64() * (durationSec * 0.03)
			for k := 0; k < nPerPub; k++ {
				dt := iets[k] * scale
				if k > 0 {
					allIET = append(allIET, dt)
				}
				t += dt
				if t < durationSec {
					events = append(events, SchedEvent{TimeNS: int64(t * 1e9), PubIdx: p})
				}
			}
		}

	case "synchronized":
		// Identical periodic clocks, all aligned in phase (phi_u = 0)
		for p := 0; p < nPub; p++ {
			for k := 0; k < nPerPub; k++ {
				t := float64(k) * periodSec
				if k > 0 {
					allIET = append(allIET, periodSec)
				}
				events = append(events, SchedEvent{TimeNS: int64(t * 1e9), PubIdx: p})
			}
		}

	case "regular":
		// Periodic clocks with independent random phase offsets in [0, T)
		for p := 0; p < nPub; p++ {
			phi := rng.Float64() * periodSec
			for k := 0; k < nPerPub; k++ {
				t := phi + float64(k)*periodSec
				if k > 0 {
					allIET = append(allIET, periodSec)
				}
				if t < durationSec {
					events = append(events, SchedEvent{TimeNS: int64(t * 1e9), PubIdx: p})
				}
			}
		}

	case "staggered":
		// Naive uniform source-side staggering: phi_u = u * T / P (ignores asymmetric WAN delays)
		for p := 0; p < nPub; p++ {
			phi := (float64(p) / float64(nPub)) * periodSec
			for k := 0; k < nPerPub; k++ {
				t := phi + float64(k)*periodSec
				if k > 0 {
					allIET = append(allIET, periodSec)
				}
				if t < durationSec {
					events = append(events, SchedEvent{TimeNS: int64(t * 1e9), PubIdx: p})
				}
			}
		}

	case "curvature_guided":
		// Latency-aware phases phi*_u minimizing receiver overflow L(phi) = sum_{v,w} (c_{v,w}(phi) - K_v)_+
		for p := 0; p < nPub; p++ {
			phiSec := 0.0
			if p < len(customPhasesMS) {
				phiSec = math.Mod(customPhasesMS[p], periodMS) / 1000.0
				if phiSec < 0 {
					phiSec += periodSec
				}
			} else {
				phiSec = (float64(p) / float64(nPub)) * periodSec
			}
			for k := 0; k < nPerPub; k++ {
				t := phiSec + float64(k)*periodSec
				if k > 0 {
					allIET = append(allIET, periodSec)
				}
				if t < durationSec {
					events = append(events, SchedEvent{TimeNS: int64(t * 1e9), PubIdx: p})
				}
			}
		}
	}

	sort.Slice(events, func(i, j int) bool {
		if events[i].TimeNS == events[j].TimeNS {
			return events[i].PubIdx < events[j].PubIdx
		}
		return events[i].TimeNS < events[j].TimeNS
	})

	// Compute per-publisher inter-event CV
	cv := 0.0
	if len(allIET) > 1 {
		mean := 0.0
		for _, v := range allIET {
			mean += v
		}
		mean /= float64(len(allIET))
		varSum := 0.0
		for _, v := range allIET {
			d := v - mean
			varSum += d * d
		}
		cv = math.Sqrt(varSum/float64(len(allIET)-1)) / math.Max(mean, 1e-9)
	}
	return events, cv
}
