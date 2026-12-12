/*
 * FIT IoT-LAB RIOT OS 2022.07 firmware for physical IEEE 802.15.4 experiments.
 *
 * Uses RIOT's unmodified GNRC IEEE 802.15.4 MAC (AT86RF231 CSMA-CA, auto-ACK,
 * hardware RSSI/LQI, and L2 netstats). Controlled via serial_aggregator commands:
 *
 *   setradio   <node_id> <channel> <tx_dbm> <retrans>
 *   probe      <exp_id> <n_probes> <period_ms>
 *   syncbeacon <exp_id>
 *   txsched    <exp_id> <policy_id> <period_ms> <phase_ms> <n_pkts> <target_id>
 *   waitsched  <exp_id> <policy_id> <period_ms> <phase_ms> <n_pkts> <target_id>
 *   txlist     <exp_id> <msg_id> <policy_id> <gap_ms> <dst1> [dst2 ... dst20]
 *   bgstart    <burst_len> <intra_ms> <inter_ms>
 *   bgstop
 *   relaymode  <enable> <n_fwd> <gap_ms> <slot_ms>
 *   stats      [reset]
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#ifdef RIOT_VERSION
#include "msg.h"
#include "shell.h"
#include "thread.h"
#include "ztimer.h"
#include "net/gnrc.h"
#include "net/gnrc/netif.h"
#include "net/gnrc/netif/hdr.h"
#include "net/gnrc/netreg.h"
#include "net/gnrc/pktbuf.h"
#include "net/netif.h"
#include "net/netopt.h"
#include "net/netstats.h"
#endif

#include "messages.h"
#include "scheduler.h"

extern void telemetry_emit_header(void);
extern void telemetry_emit_record(const curvature_telemetry_rec_t *rec);

static uint16_t g_node_id = 1u;
static uint32_t g_seq_counter = 0u;
static curvature_scheduler_t g_sched;

#ifdef RIOT_VERSION
static gnrc_netif_t *g_netif = NULL;
static char rx_thread_stack[THREAD_STACKSIZE_DEFAULT + 512];
static msg_t rx_msg_queue[64];

/* Over-the-air hardware SYNC barrier for sub-millisecond alignment in Experiment A */
static volatile int g_sync_armed = 0;
static volatile uint16_t g_sync_exp_id = 0u;
static volatile uint32_t g_sync_rx_us = 0u;
static volatile int g_sync_fired = 0;

/* Physical co-channel burst traffic generator (CSMA-CA enabled, isolated PAN 0xCAFE) */
static char bg_thread_stack[THREAD_STACKSIZE_SMALL + 256];
static volatile int g_bg_active = 0;
static volatile uint32_t g_bg_burst_len = 3u;
static volatile uint32_t g_bg_intra_ms = 4u;
static volatile uint32_t g_bg_inter_ms = 25u;
static volatile uint32_t g_bg_sent = 0u;

/* Physical multi-hop relay forwarding engine (non-blocking worker + 64-entry dedup table) */
typedef struct {
    uint16_t exp_id;
    uint32_t msg_id;
    uint16_t source_id;
    uint8_t policy_id;
    uint8_t next_hop;
} relay_job_t;

#define RELAY_QUEUE_CAP 32u
#define RELAY_SEEN_CAP  64u
static char relay_thread_stack[THREAD_STACKSIZE_SMALL + 512];
static volatile int g_relay_enabled = 0;
static volatile uint32_t g_relay_nfwd = 2u;
static volatile uint32_t g_relay_gap_ms = 8u;
static volatile uint32_t g_relay_slot_ms = 22u;
static volatile uint32_t g_relay_guard_ms = 80u;
static volatile uint32_t g_relay_max_hops = 2u;
static volatile uint32_t g_relay_hop_guard_ms = 240u;
static volatile uint32_t g_relay_fwd_count = 0u;
static relay_job_t g_relay_q[RELAY_QUEUE_CAP];
static volatile uint32_t g_relay_q_head = 0u;
static volatile uint32_t g_relay_q_tail = 0u;
static uint32_t g_seen_keys[RELAY_SEEN_CAP];
static uint32_t g_seen_cursor = 0u;

static void relay_reset_state(void) {
    memset(g_seen_keys, 0, sizeof(g_seen_keys));
    g_seen_cursor = 0u;
    g_relay_q_head = 0u;
    g_relay_q_tail = 0u;
    g_relay_fwd_count = 0u;
}

static int relay_mark_if_novel(uint16_t exp_id, uint32_t msg_id) {
    uint32_t key = (((uint32_t)exp_id & 0xFFFFu) << 16) | (msg_id & 0xFFFFu) | 0x80000000u;
    for (uint32_t i = 0; i < RELAY_SEEN_CAP; ++i) {
        if (g_seen_keys[i] == key) {
            return 0;
        }
    }
    g_seen_keys[g_seen_cursor % RELAY_SEEN_CAP] = key;
    g_seen_cursor++;
    return 1;
}

static gnrc_netif_t *get_radio_netif(void) {
    if (g_netif == NULL) {
        g_netif = gnrc_netif_iter(NULL);
    }
    return g_netif;
}

static void read_l2_stats(netstats_t *st) {
    memset(st, 0, sizeof(*st));
    gnrc_netif_t *nif = get_radio_netif();
    if (nif != NULL) {
        netif_get_opt(&nif->netif, NETOPT_STATS, NETSTATS_LAYER2, st, sizeof(*st));
    }
}

static void reset_l2_stats(void) {
    gnrc_netif_t *nif = get_radio_netif();
    if (nif != NULL) {
        netif_set_opt(&nif->netif, NETOPT_STATS, NETSTATS_LAYER2, NULL, 0);
    }
}

static int send_l2_frame(const curvature_packet_t *pkt_data, uint16_t target_id, int is_bcast) {
    gnrc_netif_t *nif = get_radio_netif();
    if (nif == NULL) {
        return -1;
    }
    gnrc_pktsnip_t *payload = gnrc_pktbuf_add(NULL, pkt_data, sizeof(*pkt_data), GNRC_NETTYPE_UNDEF);
    if (payload == NULL) {
        return -2;
    }
    uint8_t dst[2];
    size_t dst_len = 0;
    uint8_t flags = 0;
    if (is_bcast) {
        flags |= GNRC_NETIF_HDR_FLAGS_BROADCAST;
    } else {
        dst[0] = (uint8_t)CURVATURE_ADDR_PREFIX;
        dst[1] = (uint8_t)(target_id & 0xFFu);
        dst_len = 2;
    }
    gnrc_pktsnip_t *hdr = gnrc_netif_hdr_build(NULL, 0, dst, dst_len);
    if (hdr == NULL) {
        gnrc_pktbuf_release(payload);
        return -3;
    }
    gnrc_netif_hdr_t *nh = (gnrc_netif_hdr_t *)hdr->data;
    nh->flags = flags;
    gnrc_pktsnip_t *full = gnrc_pkt_prepend(payload, hdr);
    int res = gnrc_netif_send(nif, full);
    if (res < 1) {
        gnrc_pktbuf_release(full);
        return -4;
    }
    return 0;
}

static void *bg_thread_fn(void *arg) {
    (void)arg;
    curvature_packet_t pkt;
    memset(&pkt, 0, sizeof(pkt));
    pkt.magic = CURVATURE_MAGIC;
    pkt.experiment_id = 777u;
    pkt.target_id = 0xFFFFu;
    pkt.hop_count = 1u;
    pkt.policy_id = 77u; /* silently ignored by RX logger; real physical CSMA-CA traffic */
    memset(pkt.payload, 0xCC, CURVATURE_PAYLOAD_BYTES);

    while (1) {
        if (!g_bg_active) {
            ztimer_sleep(ZTIMER_MSEC, 25);
            continue;
        }
        uint32_t blen = g_bg_burst_len;
        uint32_t intra = g_bg_intra_ms;
        uint32_t inter = g_bg_inter_ms;
        pkt.source_id = g_node_id;
        pkt.sender_id = g_node_id;
        for (uint32_t k = 0; k < blen && g_bg_active; ++k) {
            pkt.message_id = g_bg_sent;
            pkt.seq_num = g_seq_counter++;
            if (send_l2_frame(&pkt, 0xFFFFu, 1) == 0) {
                g_bg_sent++;
            }
            if (k + 1u < blen && intra > 0u) {
                ztimer_sleep(ZTIMER_MSEC, intra);
            }
        }
        if (inter > 0u) {
            ztimer_sleep(ZTIMER_MSEC, inter);
        }
    }
    return NULL;
}

static void *relay_thread_fn(void *arg) {
    (void)arg;
    curvature_packet_t fwd;
    while (1) {
        if (g_relay_q_head == g_relay_q_tail) {
            ztimer_sleep(ZTIMER_MSEC, 3);
            continue;
        }
        relay_job_t job = g_relay_q[g_relay_q_head % RELAY_QUEUE_CAP];
        g_relay_q_head++;
        if (!g_relay_enabled) {
            continue;
        }
        /* Guard delay lets prior hop finish; 32-node TDMA slot prevents relay-relay collisions */
        uint32_t base_guard = (job.next_hop <= 2u) ? g_relay_guard_ms : g_relay_hop_guard_ms;
        uint32_t slot_idx = (g_node_id > 0u) ? (((uint32_t)(g_node_id - 1u)) & 0x1Fu) : 0u;
        uint32_t slot_delay = base_guard + slot_idx * g_relay_slot_ms;
        if (slot_delay > 0u) {
            ztimer_sleep(ZTIMER_MSEC, slot_delay);
        }
        memset(&fwd, 0, sizeof(fwd));
        fwd.magic = CURVATURE_MAGIC;
        fwd.experiment_id = job.exp_id;
        fwd.message_id = job.msg_id;
        fwd.source_id = job.source_id;
        fwd.sender_id = g_node_id;
        fwd.target_id = 0xFFFFu;
        fwd.hop_count = job.next_hop;
        fwd.policy_id = job.policy_id;
        memset(fwd.payload, 0x6E, CURVATURE_PAYLOAD_BYTES);

        uint32_t nfwd = g_relay_nfwd;
        uint32_t gap = g_relay_gap_ms;
        for (uint32_t k = 0; k < nfwd && g_relay_enabled; ++k) {
            fwd.seq_num = g_seq_counter++;
            if (send_l2_frame(&fwd, 0xFFFFu, 1) == 0) {
                g_relay_fwd_count++;
            }
            if (k + 1u < nfwd && gap > 0u) {
                ztimer_sleep(ZTIMER_MSEC, gap);
            }
        }
    }
    return NULL;
}

static void *rx_thread_fn(void *arg) {
    (void)arg;
    msg_init_queue(rx_msg_queue, 64);
    gnrc_netreg_entry_t entry = GNRC_NETREG_ENTRY_INIT_PID(
        GNRC_NETREG_DEMUX_CTX_ALL, thread_getpid()
    );
    gnrc_netreg_register(GNRC_NETTYPE_UNDEF, &entry);

    msg_t m;
    while (1) {
        msg_receive(&m);
        if (m.type == GNRC_NETAPI_MSG_TYPE_RCV) {
            gnrc_pktsnip_t *pkt = (gnrc_pktsnip_t *)m.content.ptr;
            uint32_t rx_us = ztimer_now(ZTIMER_USEC);
            int16_t rssi = 0;
            uint8_t lqi = 0;

            gnrc_pktsnip_t *nh_snip = gnrc_pktsnip_search_type(pkt, GNRC_NETTYPE_NETIF);
            if (nh_snip != NULL && nh_snip->size >= sizeof(gnrc_netif_hdr_t)) {
                const gnrc_netif_hdr_t *nh = (const gnrc_netif_hdr_t *)nh_snip->data;
                rssi = nh->rssi;
                lqi = nh->lqi;
            }
            gnrc_pktsnip_t *u_snip = gnrc_pktsnip_search_type(pkt, GNRC_NETTYPE_UNDEF);
            if (u_snip != NULL && u_snip->size >= sizeof(curvature_packet_t)) {
                curvature_packet_t p;
                memcpy(&p, u_snip->data, sizeof(p));
                if (p.magic == CURVATURE_MAGIC) {
                    if (p.policy_id == 77u) {
                        /* Background co-channel traffic: real PHY contention, silent in serial log */
                    } else if (p.policy_id == 88u) {
                        if (g_sync_armed && p.experiment_id == g_sync_exp_id) {
                            g_sync_rx_us = rx_us;
                            g_sync_fired = 1;
                            g_sync_armed = 0;
                        }
                    } else {
                        printf("RX,%u,%u,%lu,%u,%u,%u,%lu,%u,%d,%u,%lu\n",
                               (unsigned)p.experiment_id,
                               (unsigned)g_node_id,
                               (unsigned long)p.message_id,
                               (unsigned)p.source_id,
                               (unsigned)p.sender_id,
                               (unsigned)p.policy_id,
                               (unsigned long)p.seq_num,
                               (unsigned)p.hop_count,
                               (int)rssi,
                               (unsigned)lqi,
                               (unsigned long)rx_us);
                        /* Physical multi-hop relay: forward novel application messages once up to max_hops */
                        if (g_relay_enabled && p.hop_count >= 1u && p.hop_count < g_relay_max_hops &&
                            p.policy_id != 99u && p.source_id != g_node_id &&
                            (p.hop_count > 1u || p.target_id == g_node_id || p.target_id == 0xFFFFu)) {
                            if (relay_mark_if_novel(p.experiment_id, p.message_id)) {
                                uint32_t next_tail = g_relay_q_tail + 1u;
                                if ((next_tail - g_relay_q_head) <= RELAY_QUEUE_CAP) {
                                    relay_job_t *slot = &g_relay_q[g_relay_q_tail % RELAY_QUEUE_CAP];
                                    slot->exp_id = p.experiment_id;
                                    slot->msg_id = p.message_id;
                                    slot->source_id = p.source_id;
                                    slot->policy_id = p.policy_id;
                                    slot->next_hop = (uint8_t)(p.hop_count + 1u);
                                    g_relay_q_tail = next_tail;
                                }
                            }
                        }
                    }
                }
            }
            gnrc_pktbuf_release(pkt);
        }
    }
    return NULL;
}

static int cmd_setradio(int argc, char **argv) {
    if (argc < 5) {
        printf("ERR usage: setradio <node_id> <channel> <tx_dbm> <retrans>\n");
        return 1;
    }
    gnrc_netif_t *nif = get_radio_netif();
    if (nif == NULL) {
        printf("ERR no_netif\n");
        return 1;
    }
    g_node_id = (uint16_t)atoi(argv[1]);
    uint16_t chan = (uint16_t)atoi(argv[2]);
    int16_t tx_dbm = (int16_t)atoi(argv[3]);
    uint8_t retrans = (uint8_t)atoi(argv[4]);
    uint16_t pan_id = CURVATURE_PAN_ID;
    uint16_t src_len = 2u;
    uint8_t short_addr[2] = { (uint8_t)CURVATURE_ADDR_PREFIX, (uint8_t)(g_node_id & 0xFFu) };
    netopt_enable_t en = NETOPT_ENABLE;

    netif_set_opt(&nif->netif, NETOPT_NID, 0, &pan_id, sizeof(pan_id));
    netif_set_opt(&nif->netif, NETOPT_ADDRESS, 0, short_addr, sizeof(short_addr));
    netif_set_opt(&nif->netif, NETOPT_SRC_LEN, 0, &src_len, sizeof(src_len));
    netif_set_opt(&nif->netif, NETOPT_CHANNEL, 0, &chan, sizeof(chan));
    netif_set_opt(&nif->netif, NETOPT_TX_POWER, 0, &tx_dbm, sizeof(tx_dbm));
    netif_set_opt(&nif->netif, NETOPT_CSMA, 0, &en, sizeof(en));
    netif_set_opt(&nif->netif, NETOPT_AUTOACK, 0, &en, sizeof(en));
    netif_set_opt(&nif->netif, NETOPT_RETRANS, 0, &retrans, sizeof(retrans));
    reset_l2_stats();

    int16_t actual_tx = 0;
    uint16_t actual_ch = 0;
    netif_get_opt(&nif->netif, NETOPT_TX_POWER, 0, &actual_tx, sizeof(actual_tx));
    netif_get_opt(&nif->netif, NETOPT_CHANNEL, 0, &actual_ch, sizeof(actual_ch));
    printf("OK radio node=%u ch=%u tx_dbm=%d retrans=%u\n",
           (unsigned)g_node_id, (unsigned)actual_ch, (int)actual_tx, (unsigned)retrans);
    return 0;
}

static int cmd_probe(int argc, char **argv) {
    if (argc < 4) {
        printf("ERR usage: probe <exp_id> <n_probes> <period_ms>\n");
        return 1;
    }
    uint16_t exp_id = (uint16_t)atoi(argv[1]);
    uint32_t n_probes = (uint32_t)strtoul(argv[2], NULL, 10);
    uint32_t period_ms = (uint32_t)strtoul(argv[3], NULL, 10);
    if (period_ms < 5u) {
        period_ms = 5u;
    }

    curvature_packet_t pkt;
    memset(&pkt, 0, sizeof(pkt));
    pkt.magic = CURVATURE_MAGIC;
    pkt.experiment_id = exp_id;
    pkt.source_id = g_node_id;
    pkt.sender_id = g_node_id;
    pkt.target_id = 0xFFFFu;
    pkt.hop_count = 1u;
    pkt.policy_id = 99u; /* probe marker */
    memset(pkt.payload, 0xA5, CURVATURE_PAYLOAD_BYTES);

    uint32_t t0 = ztimer_now(ZTIMER_USEC);
    uint32_t sent = 0u;
    for (uint32_t k = 0; k < n_probes; ++k) {
        uint32_t target_us = t0 + k * period_ms * 1000u;
        uint32_t now = ztimer_now(ZTIMER_USEC);
        if (target_us > now) {
            ztimer_sleep(ZTIMER_USEC, target_us - now);
        }
        pkt.message_id = k;
        pkt.seq_num = g_seq_counter++;
        pkt.sched_tx_us = k * period_ms * 1000u;
        pkt.ota_tx_us = ztimer_now(ZTIMER_USEC) - t0;
        if (send_l2_frame(&pkt, 0xFFFFu, 1) == 0) {
            sent++;
        }
    }
    printf("PROBE_DONE,%u,%u,%lu\n", (unsigned)exp_id, (unsigned)g_node_id, (unsigned long)sent);
    return 0;
}

static int cmd_syncbeacon(int argc, char **argv) {
    if (argc < 2) {
        printf("ERR usage: syncbeacon <exp_id>\n");
        return 1;
    }
    uint16_t exp_id = (uint16_t)atoi(argv[1]);
    curvature_packet_t pkt;
    memset(&pkt, 0, sizeof(pkt));
    pkt.magic = CURVATURE_MAGIC;
    pkt.experiment_id = exp_id;
    pkt.source_id = g_node_id;
    pkt.sender_id = g_node_id;
    pkt.target_id = 0xFFFFu;
    pkt.policy_id = 88u; /* hardware OTA sync marker */
    /* Send 3 rapid beacons 3 ms apart for >99.999% capture; first triggers g_sync_fired */
    send_l2_frame(&pkt, 0xFFFFu, 1);
    ztimer_sleep(ZTIMER_MSEC, 3);
    send_l2_frame(&pkt, 0xFFFFu, 1);
    ztimer_sleep(ZTIMER_MSEC, 3);
    send_l2_frame(&pkt, 0xFFFFu, 1);
    printf("SYNC_SENT,%u,%lu\n", (unsigned)exp_id, (unsigned long)ztimer_now(ZTIMER_USEC));
    return 0;
}

static int run_txsched_core(uint16_t exp_id, uint8_t policy_id, uint32_t period_ms,
                            uint32_t phase_ms, uint32_t n_pkts, uint16_t target_id,
                            int wait_ota_sync) {
    reset_l2_stats();
    uint32_t t0 = 0u;
    if (wait_ota_sync) {
        g_sync_exp_id = exp_id;
        g_sync_fired = 0;
        g_sync_armed = 1;
        printf("ARMED,%u,%u\n", (unsigned)exp_id, (unsigned)g_node_id);
        uint32_t deadline = ztimer_now(ZTIMER_USEC) + 2500000u; /* 2.5 s safety timeout */
        while (!g_sync_fired && (int32_t)(deadline - ztimer_now(ZTIMER_USEC)) > 0) {
            ztimer_sleep(ZTIMER_USEC, 200u);
        }
        g_sync_armed = 0;
        if (!g_sync_fired) {
            printf("TXSKIP,%u,%u,%u\n", (unsigned)exp_id, (unsigned)g_node_id, (unsigned)policy_id);
            return 0;
        }
        t0 = g_sync_rx_us + 25000u;
    } else {
        t0 = ztimer_now(ZTIMER_USEC);
    }

    curvature_packet_t pkt;
    memset(&pkt, 0, sizeof(pkt));
    pkt.magic = CURVATURE_MAGIC;
    pkt.experiment_id = exp_id;
    pkt.source_id = g_node_id;
    pkt.sender_id = g_node_id;
    pkt.target_id = target_id;
    pkt.hop_count = 1u;
    pkt.policy_id = policy_id;
    memset(pkt.payload, 0x5A, CURVATURE_PAYLOAD_BYTES);

    uint32_t queued_ok = 0u;
    uint32_t max_jitter_us = 0u;
    uint64_t sum_jitter_us = 0u;
    for (uint32_t k = 0; k < n_pkts; ++k) {
        uint32_t rel_sched_us = (k * period_ms + phase_ms) * 1000u;
        uint32_t target_us = t0 + rel_sched_us;
        uint32_t now = ztimer_now(ZTIMER_USEC);
        if ((int32_t)(target_us - now) > 0) {
            ztimer_sleep(ZTIMER_USEC, target_us - now);
        }
        uint32_t pre_tx = ztimer_now(ZTIMER_USEC);
        pkt.message_id = k;
        pkt.seq_num = g_seq_counter++;
        pkt.sched_tx_us = rel_sched_us;
        pkt.ota_tx_us = pre_tx - t0;
        if (send_l2_frame(&pkt, target_id, 0) == 0) {
            queued_ok++;
        }
        uint32_t post_tx = ztimer_now(ZTIMER_USEC);
        uint32_t tx_dur = post_tx - pre_tx;
        sum_jitter_us += tx_dur;
        if (tx_dur > max_jitter_us) {
            max_jitter_us = tx_dur;
        }
    }
    ztimer_sleep(ZTIMER_MSEC, 60);
    netstats_t st;
    read_l2_stats(&st);
    uint32_t mean_tx_us = (queued_ok > 0u) ? (uint32_t)(sum_jitter_us / queued_ok) : 0u;
    printf("TXSUM,%u,%u,%u,%lu,%lu,%lu,%lu,%lu,%lu,%lu\n",
           (unsigned)exp_id, (unsigned)g_node_id, (unsigned)policy_id,
           (unsigned long)queued_ok,
           (unsigned long)st.tx_unicast_count,
           (unsigned long)st.tx_success,
           (unsigned long)st.tx_failed,
           (unsigned long)st.rx_count,
           (unsigned long)mean_tx_us,
           (unsigned long)max_jitter_us);
    return 0;
}

static int cmd_txsched(int argc, char **argv) {
    if (argc < 7) {
        printf("ERR usage: txsched <exp_id> <policy_id> <period_ms> <phase_ms> <n_pkts> <target_id>\n");
        return 1;
    }
    return run_txsched_core(
        (uint16_t)atoi(argv[1]), (uint8_t)atoi(argv[2]),
        (uint32_t)strtoul(argv[3], NULL, 10), (uint32_t)strtoul(argv[4], NULL, 10),
        (uint32_t)strtoul(argv[5], NULL, 10), (uint16_t)atoi(argv[6]), 0
    );
}

static int cmd_waitsched(int argc, char **argv) {
    if (argc < 7) {
        printf("ERR usage: waitsched <exp_id> <policy_id> <period_ms> <phase_ms> <n_pkts> <target_id>\n");
        return 1;
    }
    return run_txsched_core(
        (uint16_t)atoi(argv[1]), (uint8_t)atoi(argv[2]),
        (uint32_t)strtoul(argv[3], NULL, 10), (uint32_t)strtoul(argv[4], NULL, 10),
        (uint32_t)strtoul(argv[5], NULL, 10), (uint16_t)atoi(argv[6]), 1
    );
}

static int cmd_txlist(int argc, char **argv) {
    if (argc < 6) {
        printf("ERR usage: txlist <exp_id> <msg_id> <policy_id> <gap_ms> <dst1> [dst2...]\n");
        return 1;
    }
    uint16_t exp_id = (uint16_t)atoi(argv[1]);
    uint32_t msg_id = (uint32_t)strtoul(argv[2], NULL, 10);
    uint8_t policy_id = (uint8_t)atoi(argv[3]);
    uint32_t gap_ms = (uint32_t)strtoul(argv[4], NULL, 10);
    if (gap_ms < 5u) {
        gap_ms = 5u;
    }

    reset_l2_stats();
    uint32_t t0 = ztimer_now(ZTIMER_USEC);
    curvature_packet_t pkt;
    memset(&pkt, 0, sizeof(pkt));
    pkt.magic = CURVATURE_MAGIC;
    pkt.experiment_id = exp_id;
    pkt.message_id = msg_id;
    pkt.source_id = g_node_id;
    pkt.sender_id = g_node_id;
    pkt.hop_count = 1u;
    pkt.policy_id = policy_id;
    memset(pkt.payload, 0x3C, CURVATURE_PAYLOAD_BYTES);

    uint32_t sent = 0u;
    for (int i = 5; i < argc; ++i) {
        uint16_t dst_id = (uint16_t)atoi(argv[i]);
        uint32_t rel_us = (uint32_t)(i - 5) * gap_ms * 1000u;
        uint32_t target_us = t0 + rel_us;
        uint32_t now = ztimer_now(ZTIMER_USEC);
        if (target_us > now) {
            ztimer_sleep(ZTIMER_USEC, target_us - now);
        }
        pkt.target_id = dst_id;
        pkt.seq_num = g_seq_counter++;
        pkt.sched_tx_us = rel_us;
        pkt.ota_tx_us = ztimer_now(ZTIMER_USEC) - t0;
        if (send_l2_frame(&pkt, dst_id, 0) == 0) {
            sent++;
        }
    }
    ztimer_sleep(ZTIMER_MSEC, 30);
    netstats_t st;
    read_l2_stats(&st);
    printf("TXLIST_DONE,%u,%u,%lu,%u,%lu,%lu,%lu,%lu\n",
           (unsigned)exp_id, (unsigned)g_node_id, (unsigned long)msg_id,
           (unsigned)policy_id, (unsigned long)sent,
           (unsigned long)st.tx_unicast_count,
           (unsigned long)st.tx_success,
           (unsigned long)st.tx_failed);
    return 0;
}

static int cmd_stats(int argc, char **argv) {
    netstats_t st;
    read_l2_stats(&st);
    printf("STATS,%u,%lu,%lu,%lu,%lu,%lu\n",
           (unsigned)g_node_id,
           (unsigned long)st.tx_unicast_count,
           (unsigned long)st.tx_success,
           (unsigned long)st.tx_failed,
           (unsigned long)st.rx_count,
           (unsigned long)st.tx_bytes);
    if (argc > 1 && strcmp(argv[1], "reset") == 0) {
        reset_l2_stats();
    }
    return 0;
}

static int cmd_bgstart(int argc, char **argv) {
    if (argc < 4) {
        printf("ERR usage: bgstart <burst_len> <intra_ms> <inter_ms>\n");
        return 1;
    }
    uint32_t blen = (uint32_t)strtoul(argv[1], NULL, 10);
    uint32_t intra = (uint32_t)strtoul(argv[2], NULL, 10);
    uint32_t inter = (uint32_t)strtoul(argv[3], NULL, 10);
    if (blen < 1u) {
        blen = 1u;
    }
    if (inter < 5u) {
        inter = 5u;
    }
    g_bg_burst_len = blen;
    g_bg_intra_ms = intra;
    g_bg_inter_ms = inter;
    g_bg_sent = 0u;
    g_bg_active = 1;
    printf("OK bgstart node=%u burst=%lu intra=%lu inter=%lu\n",
           (unsigned)g_node_id, (unsigned long)blen, (unsigned long)intra, (unsigned long)inter);
    return 0;
}

static int cmd_bgstop(int argc, char **argv) {
    (void)argc;
    (void)argv;
    g_bg_active = 0;
    printf("OK bgstop node=%u sent=%lu\n", (unsigned)g_node_id, (unsigned long)g_bg_sent);
    return 0;
}

static int cmd_relaymode(int argc, char **argv) {
    if (argc < 2) {
        printf("ERR usage: relaymode <enable> [n_fwd] [gap_ms] [slot_ms] [guard_ms] [max_hops] [hop_guard_ms]\n");
        return 1;
    }
    int en = atoi(argv[1]);
    g_relay_enabled = 0;
    relay_reset_state();
    if (en) {
        g_relay_nfwd = (argc >= 3) ? (uint32_t)strtoul(argv[2], NULL, 10) : 2u;
        g_relay_gap_ms = (argc >= 4) ? (uint32_t)strtoul(argv[3], NULL, 10) : 8u;
        g_relay_slot_ms = (argc >= 5) ? (uint32_t)strtoul(argv[4], NULL, 10) : 22u;
        g_relay_guard_ms = (argc >= 6) ? (uint32_t)strtoul(argv[5], NULL, 10) : 80u;
        g_relay_max_hops = (argc >= 7) ? (uint32_t)strtoul(argv[6], NULL, 10) : 2u;
        g_relay_hop_guard_ms = (argc >= 8) ? (uint32_t)strtoul(argv[7], NULL, 10) : 240u;
        if (g_relay_nfwd < 1u) {
            g_relay_nfwd = 1u;
        }
        if (g_relay_max_hops < 2u) {
            g_relay_max_hops = 2u;
        }
        if (g_relay_max_hops > 6u) {
            g_relay_max_hops = 6u;
        }
        g_relay_enabled = 1;
    }
    printf("OK relaymode node=%u en=%d nfwd=%lu gap=%lu slot=%lu guard=%lu maxh=%lu hguard=%lu\n",
           (unsigned)g_node_id, g_relay_enabled,
           (unsigned long)g_relay_nfwd, (unsigned long)g_relay_gap_ms,
           (unsigned long)g_relay_slot_ms, (unsigned long)g_relay_guard_ms,
           (unsigned long)g_relay_max_hops, (unsigned long)g_relay_hop_guard_ms);
    return 0;
}

static const shell_command_t shell_commands[] = {
    { "setradio",   "Configure short addr, channel, TX dBm, retrans", cmd_setradio },
    { "probe",      "Broadcast link-characterization probes", cmd_probe },
    { "syncbeacon", "Broadcast OTA hardware sync trigger", cmd_syncbeacon },
    { "txsched",    "Run Exp A periodic unicast schedule immediately", cmd_txsched },
    { "waitsched",  "Arm Exp A periodic unicast schedule on OTA sync", cmd_waitsched },
    { "txlist",     "Run Exp B frozen recipient attempt list", cmd_txlist },
    { "bgstart",    "Start physical co-channel burst background traffic", cmd_bgstart },
    { "bgstop",     "Stop physical co-channel burst background traffic", cmd_bgstop },
    { "relaymode",  "Configure physical 2-hop relay forwarding", cmd_relaymode },
    { "stats",      "Print (and optionally reset) L2 netstats", cmd_stats },
    { NULL, NULL, NULL }
};

int main(void) {
    scheduler_init(&g_sched, 1u, 16u, POLICY_CURVATURE_GUIDED, 250000u, 2026u);
    thread_create(
        rx_thread_stack, sizeof(rx_thread_stack),
        THREAD_PRIORITY_MAIN - 1, THREAD_CREATE_STACKTEST,
        rx_thread_fn, NULL, "rx_curvature"
    );
    thread_create(
        relay_thread_stack, sizeof(relay_thread_stack),
        THREAD_PRIORITY_MAIN - 1, THREAD_CREATE_STACKTEST,
        relay_thread_fn, NULL, "relay_2hop"
    );
    thread_create(
        bg_thread_stack, sizeof(bg_thread_stack),
        THREAD_PRIORITY_MAIN + 1, THREAD_CREATE_STACKTEST,
        bg_thread_fn, NULL, "bg_traffic"
    );
    telemetry_emit_header();
    printf("READY curvature_wireless\n");
    char line_buf[SHELL_BUFSIZE];
    shell_run(shell_commands, line_buf, SHELL_BUFSIZE);
    return 0;
}
#else
int main(void) {
    scheduler_init(&g_sched, 1u, 16u, POLICY_CURVATURE_GUIDED, 250000u, 2026u);
    (void)g_node_id;
    (void)g_seq_counter;
    telemetry_emit_header();
    return 0;
}
#endif
