// One process per VM and trial. Only stdin/stdout carry controller messages.
// All hosts are ephemeral and their public IDs are exchanged before dialing.
package main

import (
	"bytes"
	"compress/gzip"
	"context"
	"encoding/binary"
	"encoding/json"
	"fmt"
	"log"
	"math"
	"net"
	"net/netip"
	"os"
	"strings"
	"sync"
	"sync/atomic"
	"time"

	lib "github.com/libp2p/go-libp2p"
	ps "github.com/libp2p/go-libp2p-pubsub"
	"github.com/libp2p/go-libp2p/core/host"
	"github.com/libp2p/go-libp2p/core/peer"
	"github.com/libp2p/go-libp2p/core/protocol"
	rcmgr "github.com/libp2p/go-libp2p/p2p/host/resource-manager"
	ma "github.com/multiformats/go-multiaddr"
)

type Config struct {
	IP, Topic                                            string
	Slot, Workers, Nodes, D, K, Window, Size, Publishers int
}
type Manifest struct {
	Addrs []string
	Edges [][2]int
}
type Start struct {
	T0, Duration, Drain int64
	Schedule            [][2]int64 // offset in ns, publisher
}

// Signed nanosecond offsets from the agreed UTC epoch; never clip negatives.
type Event struct {
	Kind          string
	Peer, Pub, ID int
	At, Sent      int64
	Window, Rank  int
}
type Trace struct {
	sync.Mutex
	Mesh                     map[peer.ID]bool
	Changes                  []string
	Bytes, Recv, Dups, Drops atomic.Int64
}

func (t *Trace) AddPeer(peer.ID, protocol.ID) {}
func (t *Trace) RemovePeer(p peer.ID)         { t.Prune(p, "") }
func (t *Trace) Join(string)                  {}
func (t *Trace) Leave(string)                 {}
func (t *Trace) Graft(p peer.ID, _ string) {
	t.Lock()
	defer t.Unlock()
	t.Mesh[p] = true
	t.Changes = append(t.Changes, fmt.Sprintf("%d +%s", time.Now().UnixNano(), p))
}
func (t *Trace) Prune(p peer.ID, _ string) {
	t.Lock()
	defer t.Unlock()
	delete(t.Mesh, p)
	t.Changes = append(t.Changes, fmt.Sprintf("%d -%s", time.Now().UnixNano(), p))
}
func (t *Trace) ValidateMessage(*ps.Message)       {}
func (t *Trace) DeliverMessage(*ps.Message)        {}
func (t *Trace) RejectMessage(*ps.Message, string) {}
func (t *Trace) DuplicateMessage(*ps.Message)      { t.Dups.Add(1) }
func (t *Trace) ThrottlePeer(peer.ID)              {}
func (t *Trace) RecvRPC(r *ps.RPC)                 { t.Recv.Add(int64(r.Size())) }
func (t *Trace) SendRPC(r *ps.RPC, _ peer.ID)      { t.Bytes.Add(int64(r.Size())) }
func (t *Trace) DropRPC(*ps.RPC, peer.ID)          { t.Drops.Add(1) }
func (t *Trace) UndeliverableMessage(*ps.Message)  { t.Drops.Add(1) }
func (t *Trace) snapshot() []string {
	t.Lock()
	defer t.Unlock()
	out := []string{}
	for id := range t.Mesh {
		out = append(out, id.String())
	}
	return out
}

type Node struct {
	sync.Mutex
	idx    int
	h      host.Host
	t      *ps.Topic
	trace  *Trace
	c      *Config
	start  time.Time
	counts map[int]int
	events []Event
}

func (n *Node) record(kind string, b []byte) bool {
	if len(b) != n.c.Size {
		return false
	}
	le := binary.LittleEndian
	pub := int(le.Uint32(b[8:]))
	if kind == "offer" && pub == n.idx {
		return true
	}
	if kind == "delivery" && pub == n.idx {
		return true
	}
	n.Lock()
	defer n.Unlock()
	if n.start.IsZero() {
		return false
	}
	e := Event{Kind: kind, Peer: n.idx, Pub: pub, ID: int(le.Uint64(b)), At: time.Since(n.start).Nanoseconds(), Sent: int64(le.Uint64(b[16:]))}
	if kind == "offer" {
		e.Window = int(math.Floor(float64(e.At) / float64(n.c.Window*1000000)))
		n.counts[e.Window]++
		e.Rank = n.counts[e.Window]
		e.Kind = "accept"
		if n.c.K > 0 && e.Rank > n.c.K {
			e.Kind = "reject"
		}
	}
	n.events = append(n.events, e)
	return e.Kind != "reject"
}
func (n *Node) validate(_ context.Context, _ peer.ID, m *ps.Message) ps.ValidationResult {
	if n.record("offer", m.GetData()) {
		return ps.ValidationAccept
	}
	return ps.ValidationReject
}
func must(err error) {
	if err != nil {
		log.Fatal(err)
	}
}
func check(ok bool, msg string) {
	if !ok {
		log.Fatal(msg)
	}
}

// Capture Linux VM counters outside the publication loop. A Windows rehearsal
// has no /proc, so the result explicitly carries an empty snapshot.
func counters() map[string]string {
	snapshot := map[string]string{}
	for _, path := range []string{"/proc/stat", "/proc/meminfo", "/proc/self/status", "/proc/net/dev"} {
		data, err := os.ReadFile(path)
		if err != nil {
			continue
		}
		for _, line := range strings.Split(string(data), "\n") {
			fields := strings.Fields(line)
			if len(fields) == 0 {
				continue
			}
			switch fields[0] {
			case "cpu", "MemAvailable:", "VmHWM:", "VmRSS:":
				snapshot[fields[0]] = line
			default:
				if path == "/proc/net/dev" && strings.Contains(line, ":") {
					snapshot[fields[0]] = line
				}
			}
		}
	}
	return snapshot
}

func main() {
	ctx, cancel := context.WithCancel(context.Background())
	defer cancel()
	in, out := json.NewDecoder(os.Stdin), json.NewEncoder(os.Stdout)
	var c Config
	must(in.Decode(&c))
	ip := net.ParseIP(c.IP)
	check(ip != nil && (ip.IsLoopback() || ip.IsPrivate()) && c.Workers > 0 && c.Slot >= 0 && c.Slot < c.Workers && c.Nodes <= 128 && c.Nodes >= c.Publishers && c.Size >= 24 && c.Window > 0 && c.K >= 0, "invalid setup")
	params := ps.DefaultGossipSubParams()
	params.D = c.D
	params.Dlo = c.D - 1
	params.Dhi = c.D + 2
	params.HeartbeatInterval = 250 * time.Millisecond
	nodes := map[int]*Node{}
	addrs := map[int]string{}
	var subs sync.WaitGroup
	for i := c.Slot; i < c.Nodes; i += c.Workers {
		addr := fmt.Sprintf("/ip4/%s/tcp/%d", c.IP, 31000+i)
		opts := []lib.Option{lib.ListenAddrStrings(addr), lib.DisableRelay()}
		if pair := os.Getenv("TNC_PRIVATE_PAIR"); pair != "" {
			// A peer can have ten planned neighbours on one private worker.
			ips := strings.Split(pair, ",")
			check(c.Workers == 2 && len(ips) == 2 && ips[0] != ips[1] && ips[c.Slot] == c.IP, "wrong private pair")
			prefixes := append([]rcmgr.NetworkPrefixLimit{}, rcmgr.DefaultNetworkPrefixLimitV4...)
			for _, raw := range ips {
				worker := netip.MustParseAddr(raw)
				check(worker.Is4() && worker.IsPrivate(), "only private workers")
				prefixes = append(prefixes, rcmgr.NetworkPrefixLimit{Network: netip.PrefixFrom(worker, 32), ConnCount: 10})
			}
			limits := rcmgr.DefaultLimits
			lib.SetDefaultServiceLimits(&limits)
			manager, err := rcmgr.NewResourceManager(rcmgr.NewFixedLimiter(limits.AutoScale()), rcmgr.WithNetworkPrefixLimit(prefixes, nil))
			must(err)
			opts = append(opts, lib.ResourceManager(manager))
		}
		h, err := lib.New(opts...)
		must(err)
		tr := &Trace{Mesh: map[peer.ID]bool{}}
		n := &Node{idx: i, h: h, c: &c, trace: tr, counts: map[int]int{}}
		router, err := ps.NewGossipSub(ctx, h, ps.WithGossipSubParams(params), ps.WithFloodPublish(false), ps.WithMessageSignaturePolicy(ps.StrictNoSign), ps.WithRawTracer(tr))
		must(err)
		must(router.RegisterTopicValidator(c.Topic, n.validate))
		n.t, err = router.Join(c.Topic)
		must(err)
		sub, err := n.t.Subscribe()
		must(err)
		nodes[i] = n
		addrs[i] = addr + "/p2p/" + h.ID().String()
		subs.Add(1)
		go func() {
			defer subs.Done()
			for {
				msg, e := sub.Next(ctx)
				if e != nil {
					return
				}
				n.record("delivery", msg.GetData())
			}
		}()
	}
	must(out.Encode(addrs))

	var m Manifest
	must(in.Decode(&m))
	check(len(m.Addrs) == c.Nodes, "incomplete manifest")
	expected := map[int]int{}
	var dial sync.WaitGroup
	for _, pair := range m.Edges {
		a, b := pair[0], pair[1]
		expected[a]++
		expected[b]++
		if n := nodes[a]; n != nil {
			addr, err := ma.NewMultiaddr(m.Addrs[b])
			must(err)
			dst, err := peer.AddrInfoFromP2pAddr(addr)
			must(err)
			dial.Add(1)
			go func() {
				defer dial.Done()
				dctx, stop := context.WithTimeout(ctx, 10*time.Second)
				defer stop()
				must(n.h.Connect(dctx, *dst))
			}()
		}
	}
	dial.Wait()
	// Allow subscriptions and graft notifications to propagate before
	// collecting the distributed graph.
	time.Sleep(1250 * time.Millisecond)
	waitUntil := time.Now().Add(12 * time.Second)
	mesh := map[int][]string{}
	for {
		ok := true
		for i, n := range nodes {
			mesh[i] = n.trace.snapshot()
			if len(n.t.ListPeers()) != expected[i] || len(mesh[i]) == 0 {
				ok = false
			}
		}
		if ok {
			break
		}
		check(time.Now().Before(waitUntil), "subscription/mesh readiness timeout")
		time.Sleep(50 * time.Millisecond)
	}
	must(out.Encode(mesh))
	var s Start
	must(in.Decode(&s))
	now := time.Now()
	epoch := now.Add(time.Duration(s.T0 - now.UnixNano()))
	check(time.Until(epoch) > 100*time.Millisecond, "missed start barrier")
	for _, n := range nodes {
		n.Lock()
		n.start = epoch
		n.Unlock()
	}
	// Dlo triggers mesh maintenance, not a connectivity guarantee. The
	// controller checks reachability on the complete directed mesh.
	time.Sleep(time.Until(epoch.Add(-1200 * time.Millisecond)))
	for {
		ready := true
		for i, n := range nodes {
			mesh[i] = n.trace.snapshot()
			if len(n.t.ListPeers()) != expected[i] || len(mesh[i]) == 0 {
				ready = false
			}
		}
		check(time.Until(epoch) > 100*time.Millisecond, "mesh not ready before start")
		if ready && time.Until(epoch) <= 450*time.Millisecond {
			break
		}
		time.Sleep(25 * time.Millisecond)
	}
	before := counters()
	wait, closeWait := newWait()
	defer closeWait()
	var pubs sync.WaitGroup
	for seq, e := range s.Schedule {
		n := nodes[int(e[1])]
		if n == nil {
			continue
		}
		target := epoch.Add(time.Duration(e[0]))
		// Leave a short margin for timer wakeup. This is one scheduler
		// per VM, even for synchronized publishers.
		wait(target)
		pubs.Add(1)
		go func() {
			defer pubs.Done()
			payload := make([]byte, c.Size)
			le := binary.LittleEndian
			le.PutUint64(payload, uint64(seq+1))
			le.PutUint32(payload[8:], uint32(n.idx))
			le.PutUint32(payload[12:], uint32(c.Slot))
			le.PutUint64(payload[16:], uint64(time.Since(epoch).Nanoseconds()))
			n.record("attempt", payload)
			kind := "published"
			if err := n.t.Publish(ctx, payload); err != nil {
				kind = "failed"
			}
			n.record(kind, payload)
		}()
	}
	time.Sleep(time.Until(epoch.Add(time.Duration(s.Duration + s.Drain))))
	drift := time.Now().UnixNano() - s.T0 - time.Since(epoch).Nanoseconds()
	after := counters()
	cancel()
	pubs.Wait()
	subs.Wait()
	var data bytes.Buffer
	gz := gzip.NewWriter(&data)
	enc := json.NewEncoder(gz)
	for i, n := range nodes {
		tr := n.trace
		tr.Lock()
		changes := append([]string(nil), tr.Changes...)
		tr.Unlock()
		n.Lock()
		must(enc.Encode(map[string]any{"peer": i, "mesh": mesh[i], "changes": changes, "events": n.events,
			"rpc_sent": tr.Bytes.Load(), "rpc_received": tr.Recv.Load(), "duplicates": tr.Dups.Load(), "drops": tr.Drops.Load()}))
		n.Unlock()
	}
	must(gz.Close())
	must(out.Encode(struct {
		Log           []byte
		Drift         int64
		Before, After map[string]string
	}{data.Bytes(), drift, before, after}))
	for _, n := range nodes {
		n.h.Close()
	}
}
