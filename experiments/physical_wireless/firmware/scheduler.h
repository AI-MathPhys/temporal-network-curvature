/*
 * Transmission and recipient scheduler for FIT IoT-LAB Experiments A & B.
 * Compiles both inside RIOT OS (arm-none-eabi-gcc) and under host gcc for unit testing.
 */
#ifndef CURVATURE_SCHEDULER_H
#define CURVATURE_SCHEDULER_H

#include <stdint.h>
#include "messages.h"

typedef struct {
    uint16_t neighbor_id;
    float p_link;          /* Calibrated directed delivery probability P_ij */
    uint16_t attempts_msg; /* Attempts already allocated for current message */
} neighbor_entry_t;

typedef struct {
    uint16_t node_id;
    uint16_t n_nodes;
    uint16_t n_neighbors;
    curvature_policy_t policy;
    uint32_t period_us;
    uint32_t phase_us;
    uint32_t rng_state;
    uint16_t rr_cursor;
    uint16_t persistent_k;
    neighbor_entry_t neighbors[CURVATURE_MAX_NEIGHBORS];
} curvature_scheduler_t;

void scheduler_init(
    curvature_scheduler_t *sched,
    uint16_t node_id,
    uint16_t n_nodes,
    curvature_policy_t policy,
    uint32_t period_us,
    uint32_t seed
);

int scheduler_add_neighbor(curvature_scheduler_t *sched, uint16_t neighbor_id, float p_link);
void scheduler_reset_message_counts(curvature_scheduler_t *sched);

/* Experiment A: deterministic periodic schedule t_{i,k} = k*T + phi_i */
uint32_t scheduler_next_tx_time_us(const curvature_scheduler_t *sched, uint32_t k);

/* Experiment B: marginal delivery benefit Delta_j(c) = P_ij * (1 - P_ij)^c */
float scheduler_marginal_benefit(float p_link, uint16_t attempts);

/* Select next eligible recipient according to active policy and increment attempt count. */
int scheduler_select_recipient(curvature_scheduler_t *sched, uint16_t *out_neighbor_id);

#endif /* CURVATURE_SCHEDULER_H */
