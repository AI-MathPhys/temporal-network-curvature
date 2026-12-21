package main

import (
	"context"
	"encoding/binary"
	ps "github.com/libp2p/go-libp2p-pubsub"
	"hash/crc32"
	"math"
	"sort"
	"sync"
	"sync/atomic"
	"time"
)

type job struct {
	data   []byte
	queued int64
	depth  int
}
type pulse struct {
	Receiver, Cycle, Depth int
	Sent, At               int64
}
type dispatch struct {
	seq    int
	n      *Node
	offset int64
}

func order(a []dispatch) {
	sort.SliceStable(a, func(i, j int) bool { return a[i].offset < a[j].offset })
}

var sink atomic.Uint32

func (n *Node) enqueue(b []byte) {
	if len(b) != n.c.Size || int(binary.LittleEndian.Uint32(b[8:])) == n.idx {
		return
	}
	n.Lock()
	n.depth++
	j := job{b, time.Since(n.start).Nanoseconds(), n.depth}
	n.Unlock()
	// The channel holds more than an entire trial.
	n.fifo <- j
}

func (n *Node) receiver(ctx context.Context, r *ps.PubSub, w *sync.WaitGroup) {
	n.fifo = make(chan job, 1024)
	ctrl, err := r.Join(n.c.Topic + "-ctrl")
	must(err)
	n.ctrl = ctrl
	sub, err := ctrl.Subscribe()
	must(err)
	w.Add(2)
	go func() {
		defer w.Done()
		for {
			select {
			case <-ctx.Done():
				return
			case j := <-n.fifo:
				start := time.Now()
				var sum uint32
				for k := 0; k < n.c.WorkScans; k++ {
					sum = crc32.Update(sum, crc32.IEEETable, j.data)
				}
				sink.Add(sum)
				floor := time.Duration(math.Ceil(1e9 / n.c.ServiceRate))
				time.Sleep(time.Until(start.Add(floor)))
				le := binary.LittleEndian
				n.Lock()
				n.depth--
				n.events = append(n.events, Event{Kind: "delivery", Peer: n.idx, Pub: int(le.Uint32(j.data[8:])), ID: int(le.Uint64(j.data)), Sent: int64(le.Uint64(j.data[16:])), Queued: j.queued, Depth: j.depth, Begin: start.Sub(n.start).Nanoseconds(), At: time.Since(n.start).Nanoseconds()})
				n.Unlock()
			}
		}
	}()
	go func() {
		defer w.Done()
		for {
			msg, err := sub.Next(ctx)
			if err != nil {
				return
			}
			b := msg.GetData()
			if len(b) != 32 {
				continue
			}
			le := binary.LittleEndian
			n.Lock()
			n.pulses = append(n.pulses, pulse{int(le.Uint32(b)), int(le.Uint32(b[4:])), int(le.Uint32(b[8:])), int64(le.Uint64(b[16:])), time.Since(n.start).Nanoseconds()})
			n.Unlock()
		}
	}()
}

// Equal control traffic on all FIFO schedules. A separate topic may form a
// different mesh, so trace its actual receipt, not an assumed WAN latency.
func (n *Node) heartbeat(ctx context.Context, w *sync.WaitGroup, s Start) {
	w.Add(1)
	go func() {
		defer w.Done()
		for cycle := 0; cycle < len(s.Schedule)/n.c.Publishers; cycle++ {
			time.Sleep(time.Until(n.start.Add(time.Duration(cycle*400+320) * time.Millisecond)))
			b := make([]byte, 32)
			le := binary.LittleEndian
			le.PutUint32(b, uint32(n.idx))
			le.PutUint32(b[4:], uint32(cycle))
			n.Lock()
			le.PutUint32(b[8:], uint32(n.depth))
			le.PutUint64(b[16:], uint64(time.Since(n.start).Nanoseconds()))
			n.Unlock()
			must(n.ctrl.Publish(ctx, b))
		}
	}()
}

// Distributed adaptation of feedback_plan. Publishers use their OWN snapshot.
// No synchronized global view or guaranteed permutation. A collision is real.
func (n *Node) phase(cut time.Time) int64 {
	n.Lock()
	defer n.Unlock()
	free := make([]float64, n.c.Nodes)
	seen := make([]int, n.c.Nodes)
	for _, p := range n.pulses {
		if p.At <= cut.Sub(n.start).Nanoseconds() && p.Cycle+1 > seen[p.Receiver] {
			seen[p.Receiver] = p.Cycle + 1
			free[p.Receiver] = float64(p.Depth) / n.c.ServiceRate
		}
	}
	chosen := make([]bool, n.c.Publishers)
	for j := 0; j < n.c.Publishers; j++ {
		best := math.Inf(1)
		winner := -1
		for k, delays := range n.c.Nominal {
			if chosen[k] {
				continue
			}
			cost, worst := 0., 0.
			for i, d := range delays {
				if i == k {
					continue
				}
				cost += math.Max(0, float64(j)*.025+d-free[i])
				worst = math.Max(worst, d)
			}
			cost -= .2 * worst
			if cost < best {
				best = cost
				winner = k
			}
		}
		if winner == n.idx {
			return int64(j) * 25000000
		}
		chosen[winner] = true
		for i, d := range n.c.Nominal[winner] {
			if i != winner {
				free[i] = math.Max(free[i], float64(j)*.025+d) + 1/n.c.ServiceRate
			}
		}
	}
	panic("publisher missing")
}
