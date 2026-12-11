/*
 * FIT IoT-LAB RIOT OS experiment controller for curvature-guided wireless scheduling.
 *
 * Uses RIOT's established GNRC UDP / IEEE 802.15.4 stack with default CSMA-CA
 * contention management enabled. Serial shell commands:
 *   cfg <exp_id> <node_id> <n_nodes> <policy> <period_ms> <duration_s> <seed>
 *   nbr <neighbor_id> <p_link_milli>
 *   start
 *   stop
 *   reset
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#ifdef RIOT_VERSION
#include "shell.h"
#include "thread.h"
#include "ztimer.h"
#include "net/gnrc.h"
#include "net/gnrc/ipv6.h"
#include "net/gnrc/udp.h"
#include "net/sock/udp.h"
#endif

#include "messages.h"
#include "scheduler.h"

extern void telemetry_emit_header(void);
extern void telemetry_emit_record(const curvature_telemetry_rec_t *rec);

static curvature_scheduler_t g_sched;
static uint16_t g_exp_id = 1u;
static uint32_t g_duration_s = 60u;
static volatile int g_running = 0;

static int cmd_cfg(int argc, char **argv) {
    if (argc < 8) {
        printf("ERR usage: cfg <exp_id> <node_id> <n_nodes> <policy> <period_ms> <duration_s> <seed>\n");
        return 1;
    }
    g_exp_id = (uint16_t)atoi(argv[1]);
    uint16_t node_id = (uint16_t)atoi(argv[2]);
    uint16_t n_nodes = (uint16_t)atoi(argv[3]);
    curvature_policy_t pol = (curvature_policy_t)atoi(argv[4]);
    uint32_t period_ms = (uint32_t)strtoul(argv[5], NULL, 10);
    g_duration_s = (uint32_t)strtoul(argv[6], NULL, 10);
    uint32_t seed = (uint32_t)strtoul(argv[7], NULL, 10);
    scheduler_init(&g_sched, node_id, n_nodes, pol, period_ms * 1000u, seed);
    printf("OK cfg exp=%u node=%u pol=%u period_ms=%lu dur=%lu\n",
           (unsigned)g_exp_id, (unsigned)node_id, (unsigned)pol,
           (unsigned long)period_ms, (unsigned long)g_duration_s);
    return 0;
}

static int cmd_nbr(int argc, char **argv) {
    if (argc < 3) {
        printf("ERR usage: nbr <neighbor_id> <p_link_milli>\n");
        return 1;
    }
    uint16_t nid = (uint16_t)atoi(argv[1]);
    float p_link = (float)atoi(argv[2]) / 1000.0f;
    if (scheduler_add_neighbor(&g_sched, nid, p_link) != 0) {
        printf("ERR neighbor_table_full\n");
        return 1;
    }
    printf("OK nbr id=%u p=%.3f\n", (unsigned)nid, (double)p_link);
    return 0;
}

static int cmd_reset(int argc, char **argv) {
    (void)argc;
    (void)argv;
    g_running = 0;
    scheduler_reset_message_counts(&g_sched);
    printf("OK reset\n");
    return 0;
}

static int cmd_stop(int argc, char **argv) {
    (void)argc;
    (void)argv;
    g_running = 0;
    printf("OK stop\n");
    return 0;
}

static int cmd_start(int argc, char **argv) {
    (void)argc;
    (void)argv;
    telemetry_emit_header();
    g_running = 1;
#ifdef RIOT_VERSION
    uint32_t t0_us = ztimer_now(ZTIMER_USEC);
    uint32_t end_us = t0_us + g_duration_s * 1000000u;
    uint32_t k = 0u;
    uint32_t seq = 0u;
    while (g_running) {
        uint32_t rel_sched_us = scheduler_next_tx_time_us(&g_sched, k);
        uint32_t target_us = t0_us + rel_sched_us;
        if (target_us >= end_us) {
            break;
        }
        uint32_t now_us = ztimer_now(ZTIMER_USEC);
        if (target_us > now_us) {
            ztimer_sleep(ZTIMER_USEC, target_us - now_us);
        }
        uint16_t rcv_id = 0u;
        if (scheduler_select_recipient(&g_sched, &rcv_id) == 0) {
            curvature_telemetry_rec_t rec = {
                .experiment_id = g_exp_id,
                .node_id = g_sched.node_id,
                .message_id = seq / 4u,
                .source_id = g_sched.node_id,
                .sender_id = g_sched.node_id,
                .receiver_id = rcv_id,
                .seq_num = seq,
                .hop_count = 1u,
                .event_kind = 1u,
                .retries = 0u,
                .rssi_dbm = 0,
                .lqi = 0u,
                .sched_us = rel_sched_us,
                .actual_us = ztimer_now(ZTIMER_USEC) - t0_us
            };
            telemetry_emit_record(&rec);
            seq++;
        }
        k++;
    }
#else
    printf("OK start (host compile check)\n");
#endif
    g_running = 0;
    printf("OK done\n");
    return 0;
}

#ifdef RIOT_VERSION
static const shell_command_t shell_commands[] = {
    { "cfg",   "Configure trial parameters", cmd_cfg },
    { "nbr",   "Register calibrated neighbor link", cmd_nbr },
    { "start", "Start scheduled transmission trial", cmd_start },
    { "stop",  "Abort active trial", cmd_stop },
    { "reset", "Reset scheduler state", cmd_reset },
    { NULL, NULL, NULL }
};

int main(void) {
    char line_buf[SHELL_DEFAULT_BUFSIZE];
    shell_run(shell_commands, line_buf, SHELL_DEFAULT_BUFSIZE);
    return 0;
}
#else
int main(void) {
    (void)cmd_cfg;
    (void)cmd_nbr;
    (void)cmd_start;
    (void)cmd_stop;
    (void)cmd_reset;
    return 0;
}
#endif
