/*
 * Structured serial telemetry logger for FIT IoT-LAB serial_aggregator collection.
 * Emits compact CSV lines prefixed with "EVT," so both scheduled and over-the-air
 * hardware timestamps, RSSI/LQI, and MAC retry counts are captured losslessly.
 */
#include <stdio.h>
#include "messages.h"

void telemetry_emit_header(void) {
    printf("EVT_HDR,exp_id,node_id,kind,msg_id,src_id,snd_id,rcv_id,seq,hop,retries,rssi,lqi,sched_us,actual_us\n");
}

void telemetry_emit_record(const curvature_telemetry_rec_t *rec) {
    printf(
        "EVT,%u,%u,%u,%lu,%u,%u,%u,%lu,%u,%u,%d,%u,%lu,%lu\n",
        (unsigned)rec->experiment_id,
        (unsigned)rec->node_id,
        (unsigned)rec->event_kind,
        (unsigned long)rec->message_id,
        (unsigned)rec->source_id,
        (unsigned)rec->sender_id,
        (unsigned)rec->receiver_id,
        (unsigned long)rec->seq_num,
        (unsigned)rec->hop_count,
        (unsigned)rec->retries,
        (int)rec->rssi_dbm,
        (unsigned)rec->lqi,
        (unsigned long)rec->sched_us,
        (unsigned long)rec->actual_us
    );
}
