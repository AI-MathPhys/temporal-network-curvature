package main

import (
	"encoding/json"
	"fmt"
	"os"
)

type EventLogRow struct {
	ExperimentID string         `json:"experiment_id"`
	RunID        string         `json:"run_id"`
	Condition    string         `json:"condition"`
	Timestamp    float64        `json:"timestamp"`
	SenderID     string         `json:"sender_id"`
	ReceiverID   string         `json:"receiver_id"`
	EventType    string         `json:"event_type"`
	MessageID    string         `json:"message_id"`
	Success      bool           `json:"success"`
	ResourceCost float64        `json:"resource_cost"`
	Metadata     map[string]any `json:"metadata"`
}

type RunSummary struct {
	ExecutionMode         string             `json:"execution_mode"`
	Stage                 string             `json:"stage"`
	NNodes                int                `json:"n_nodes"`
	NPublishers           int                `json:"n_publishers"`
	NSites                int                `json:"n_sites"`
	DMesh                 int                `json:"d_mesh"`
	Schedule              string             `json:"schedule"`
	ValCap                int                `json:"val_cap"`
	ValWindowMS           int                `json:"val_window_ms"`
	PeriodMS              float64            `json:"period_ms"`
	InterSiteDelayMS      float64            `json:"inter_site_delay_ms"`
	InterSiteJitterMS     float64            `json:"inter_site_jitter_ms"`
	DeadlineMS            float64            `json:"deadline_ms"`
	PayloadBytes          int                `json:"payload_bytes"`
	DurationSec           float64            `json:"duration_sec"`
	Seed                  int64              `json:"seed"`
	PublishedMsgs         int64              `json:"published_msgs"`
	OfferedValidations    int64              `json:"offered_validations"`
	AcceptedValidations   int64              `json:"accepted_validations"`
	RejectedValidations   int64              `json:"rejected_validations"`
	UniqueDeliveries      int64              `json:"unique_deliveries"`
	DuplicateDeliveries   int64              `json:"duplicate_deliveries"`
	WireRPCEvents         int64              `json:"wire_rpc_events"`
	WireRPCBytes          int64              `json:"wire_rpc_bytes"`
	ObservedAdmitRate     float64            `json:"observed_admit_rate"`
	RejectRate            float64            `json:"reject_rate"`
	ClippingTheoryAdmit   float64            `json:"clipping_theory_admit_1_minus_Lrecv"`
	ClippingAbsErr        float64            `json:"clipping_abs_err"`
	TotalDeliverySuccess  float64            `json:"total_delivery_success"`
	FracReachedDeadline   float64            `json:"frac_reached_deadline"`
	MeanReachPerMsg       float64            `json:"mean_reach_per_msg"`
	MedianLatencyMS       float64            `json:"median_latency_ms"`
	P95LatencyMS          float64            `json:"p95_latency_ms"`
	UsefulDeliveriesPerKB float64            `json:"useful_deliveries_per_kb"`
	LPub                  []float64          `json:"L_pub_1_to_16"`
	LRecv                 []float64          `json:"L_recv_1_to_16"`
	PubClockCV            float64            `json:"per_publisher_iet_cv"`
	SiteDelaySummaryMS    map[string]float64 `json:"site_delay_summary_ms"`
	CalibPubToSiteDelayMS map[string]float64 `json:"calib_pub_to_site_delay_ms,omitempty"`
}

func peerLabel(idx int) string {
	return fmt.Sprintf("peer-%03d", idx)
}

func msgLabel(id uint64) string {
	return fmt.Sprintf("msg-%06d", id)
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

func writeEventJSONL(path string, rows []EventLogRow) error {
	f, err := os.Create(path)
	if err != nil {
		return err
	}
	defer f.Close()
	enc := json.NewEncoder(f)
	for _, r := range rows {
		if err := enc.Encode(r); err != nil {
			return err
		}
	}
	return nil
}
