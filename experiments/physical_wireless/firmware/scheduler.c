/*
 * Deterministic transmission-phase and recipient-allocation scheduler.
 */
#include "scheduler.h"
#include <math.h>
#include <string.h>

static uint32_t xorshift32(uint32_t *state) {
    uint32_t x = *state;
    if (x == 0u) {
        x = 0x9E3779B9u;
    }
    x ^= x << 13;
    x ^= x >> 17;
    x ^= x << 5;
    *state = x;
    return x;
}

void scheduler_init(
    curvature_scheduler_t *sched,
    uint16_t node_id,
    uint16_t n_nodes,
    curvature_policy_t policy,
    uint32_t period_us,
    uint32_t seed
) {
    memset(sched, 0, sizeof(*sched));
    sched->node_id = node_id;
    sched->n_nodes = (n_nodes > 0u) ? n_nodes : 1u;
    sched->policy = policy;
    sched->period_us = period_us;
    sched->rng_state = seed ^ ((uint32_t)node_id * 2654435761u);
    if (sched->rng_state == 0u) {
        sched->rng_state = 1u;
    }
    sched->persistent_k = 2u;

    if (policy == POLICY_SYNCHRONIZED) {
        sched->phase_us = 0u;
    } else if (policy == POLICY_STAGGERED) {
        sched->phase_us = (uint32_t)(((uint64_t)(node_id % sched->n_nodes) * (uint64_t)period_us) / (uint64_t)sched->n_nodes);
    } else if (policy == POLICY_RANDOM_PHASE) {
        sched->phase_us = (period_us > 0u) ? (xorshift32(&sched->rng_state) % period_us) : 0u;
    } else {
        sched->phase_us = (uint32_t)(((uint64_t)(node_id % sched->n_nodes) * (uint64_t)period_us) / (uint64_t)sched->n_nodes);
    }
}

int scheduler_add_neighbor(curvature_scheduler_t *sched, uint16_t neighbor_id, float p_link) {
    if (sched->n_neighbors >= CURVATURE_MAX_NEIGHBORS) {
        return -1;
    }
    if (p_link < 0.0f) {
        p_link = 0.0f;
    } else if (p_link > 1.0f) {
        p_link = 1.0f;
    }
    neighbor_entry_t *e = &sched->neighbors[sched->n_neighbors++];
    e->neighbor_id = neighbor_id;
    e->p_link = p_link;
    e->attempts_msg = 0u;
    return 0;
}

void scheduler_reset_message_counts(curvature_scheduler_t *sched) {
    for (uint16_t i = 0; i < sched->n_neighbors; ++i) {
        sched->neighbors[i].attempts_msg = 0u;
    }
}

uint32_t scheduler_next_tx_time_us(const curvature_scheduler_t *sched, uint32_t k) {
    return k * sched->period_us + sched->phase_us;
}

float scheduler_marginal_benefit(float p_link, uint16_t attempts) {
    if (p_link <= 0.0f) {
        return 0.0f;
    }
    if (p_link >= 1.0f) {
        return (attempts == 0u) ? 1.0f : 0.0f;
    }
    return p_link * powf(1.0f - p_link, (float)attempts);
}

int scheduler_select_recipient(curvature_scheduler_t *sched, uint16_t *out_neighbor_id) {
    if (sched->n_neighbors == 0u || out_neighbor_id == NULL) {
        return -1;
    }

    uint16_t chosen_idx = 0u;
    switch (sched->policy) {
        case POLICY_PERSISTENT: {
            uint16_t k = (sched->persistent_k < sched->n_neighbors) ? sched->persistent_k : sched->n_neighbors;
            if (k == 0u) {
                k = 1u;
            }
            chosen_idx = sched->rr_cursor % k;
            sched->rr_cursor = (uint16_t)((sched->rr_cursor + 1u) % k);
            break;
        }
        case POLICY_UNIFORM_RANDOM: {
            chosen_idx = (uint16_t)(xorshift32(&sched->rng_state) % sched->n_neighbors);
            break;
        }
        case POLICY_ROUND_ROBIN: {
            chosen_idx = sched->rr_cursor % sched->n_neighbors;
            sched->rr_cursor = (uint16_t)((sched->rr_cursor + 1u) % sched->n_neighbors);
            break;
        }
        case POLICY_CURVATURE_GUIDED: {
            float best_val = -1.0f;
            for (uint16_t i = 0; i < sched->n_neighbors; ++i) {
                float delta = scheduler_marginal_benefit(
                    sched->neighbors[i].p_link,
                    sched->neighbors[i].attempts_msg
                );
                if (delta > best_val) {
                    best_val = delta;
                    chosen_idx = i;
                }
            }
            break;
        }
        default: {
            chosen_idx = sched->rr_cursor % sched->n_neighbors;
            sched->rr_cursor = (uint16_t)((sched->rr_cursor + 1u) % sched->n_neighbors);
            break;
        }
    }

    sched->neighbors[chosen_idx].attempts_msg++;
    *out_neighbor_id = sched->neighbors[chosen_idx].neighbor_id;
    return 0;
}
