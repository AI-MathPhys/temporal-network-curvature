/*
 * Wire packet schema and telemetry structs for FIT IoT-LAB curvature experiments.
 * Every over-the-air IEEE 802.15.4 frame carries experiment_id, message_id,
 * source_id, sender_id, target_id, seq_num, hop_count, and a 32-byte payload.
 */
#ifndef CURVATURE_MESSAGES_H
#define CURVATURE_MESSAGES_H

#include <stdint.h>

#ifndef CURVATURE_PAYLOAD_BYTES
#define CURVATURE_PAYLOAD_BYTES 32
#endif

#define CURVATURE_MAGIC 0x4356u /* 'CV' */
#define CURVATURE_PAN_ID 0xCAFEu
#define CURVATURE_ADDR_PREFIX 0x43u
#define CURVATURE_UDP_PORT 8808u
#define CURVATURE_MAX_NEIGHBORS 32

typedef enum {
    POLICY_SYNCHRONIZED = 0,
    POLICY_RANDOM_PHASE = 1,
    POLICY_STAGGERED = 2,
    POLICY_PERSISTENT = 3,
    POLICY_UNIFORM_RANDOM = 4,
    POLICY_ROUND_ROBIN = 5,
    POLICY_CURVATURE_GUIDED = 6
} curvature_policy_t;

typedef struct __attribute__((packed)) {
    uint16_t magic;
    uint16_t experiment_id;
    uint32_t message_id;
    uint16_t source_id;
    uint16_t sender_id;
    uint16_t target_id;
    uint32_t seq_num;
    uint8_t hop_count;
    uint8_t policy_id;
    uint32_t sched_tx_us;
    uint32_t ota_tx_us;
    uint8_t payload[CURVATURE_PAYLOAD_BYTES];
} curvature_packet_t;

typedef struct {
    uint16_t experiment_id;
    uint16_t node_id;
    uint32_t message_id;
    uint16_t source_id;
    uint16_t sender_id;
    uint16_t receiver_id;
    uint32_t seq_num;
    uint8_t hop_count;
    uint8_t event_kind;   /* 0=TX_SCHED, 1=TX_DONE, 2=RX_OK, 3=TX_FAIL */
    uint8_t retries;
    int8_t rssi_dbm;
    uint8_t lqi;
    uint32_t sched_us;
    uint32_t actual_us;
} curvature_telemetry_rec_t;

#endif /* CURVATURE_MESSAGES_H */
