"""Additional, non-identifying checks and independent endpoint summaries."""
import os,sys,json
from pathlib import Path
from project import connect
os.chdir(sys.argv[1])
db=connect("3GB")
out=Path("checks")
out.mkdir(exist_ok=True)
def run(name,query):
    p=out/(name+".csv")
    if p.exists():
        return
    df=db.execute(query).df()
    df.to_csv(p,index=False)
    print(name,df.head().to_string(index=False),flush=True)

run("solana", """select code,flag,count(*) n,min(slot) first_slot,max(slot) last_slot,
  countif(field1='' or field2='') empty_id,countif(field1=field2) equal_fields,
  countif(try_cast(field3 as double) is not null) numeric_field3
  from 'solana/*.parquet' group by all order by n desc""")
run("routing","""select count(*) n,sum(ann) announcements,sum(wd) withdrawals,
 countif(ann>0 and wd>0) mixed,countif(ann=0 and wd=0) empty,
 countif(octet_length(path_bytes)>0) with_path,
 approx_count_distinct(hash(width,path_bytes)) approximate_distinct_path_encodings
 from 'routing/*.parquet'""")
run("ris_activity","""select floor((ts-1756684800000000)/3600000000)::int hour_utc,count(*) n,
 count(distinct src) sessions,countif(ann>0) announcing,countif(wd>0) withdrawing
 from 'events/ripe.parquet' group by all order by 1""")
run("google_lifecycle","""select term,count(*) n,count(duration_us) matched,min(duration_us) shortest_us,
 median(duration_us) median_us,max(duration_us) longest_us from 'events/google.parquet' group by all order by 1""")
run("google_load","""with cohorts as (select src,ts//60000000 minute_bin,count(*) schedules,
 count(duration_us) observed,countif(duration_us is not null and term=4) finished
 from 'events/google.parquet' group by all)
 select floor(log2(schedules))::int log2_starts,count(*) machine_minutes,sum(schedules) starts,
 sum(observed) matched,sum(finished) finished,sum(finished)/sum(observed) finish_fraction
 from cohorts group by all order by 1""")
run("google_rows","""select event_type,count(*) n,countif(timestamp=0) initial,
 countif(timestamp>=9223372036854775807) sentinel,countif(machine_id is null) missing_machine
 from read_parquet('task_events/*.parquet',union_by_name=true) group by all order by 1""")
run("nasdaq_lifecycle","""select code,count(*) n,countif(age>=0) linked,min(age) minimum,
 approx_quantile(age,0.5) filter(age>=0) median_age_ns,max(age) maximum from 'nasdaq/*.parquet' group by all order by 1""")
run("nasdaq_activity","""with bins as (select stock, ts//60000000000 minute_bin,count(*) messages,
 countif(code in ('E','C')) executions from 'nasdaq/*.parquet' where age>=0 group by all)
 select floor(log2(messages))::int log2_messages,count(*) symbol_minutes,sum(messages) messages,
 sum(executions) executed_messages,sum(executions)/sum(messages) execution_message_fraction
 from bins group by all order by 1""")
run("mawi_protocol","""select proto,count(*) n,countif(ports=1) with_ports,
 sum(wire) wire_bytes,countif(addr1=addr2) self_ip from 'mawi/*.parquet' group by all order by 2 desc""")
run("alibaba_rows","""select lower(rpctype) call_type,count(*) n,
 countif(try_cast(rt as bigint)<0) negative_rt,
 countif(try_cast(rt as bigint) is null) missing_rt,
 countif(length(um)=64 and length(dm)=64 and um<>dm and try_cast(rt as bigint)>=0) candidate,
 countif(traceid='' or rpcid='') blank_request from 'alibaba/*.parquet' group by all order by 2 desc""")
if len(list(Path("events/alibaba").glob("*.parquet")))==145:
    run("cloud_load","""with bins as (select dst,ts//1000 second_bin,count(*) calls,sum(duration_ms) total,
     countif(duration_ms>=100) slow from 'events/alibaba/*.parquet' group by all)
     select floor(log2(calls))::int log2_calls,count(*) service_seconds,sum(calls) calls,
     sum(total)/sum(calls) mean_ms,sum(slow)/sum(calls) fraction_at_least_100_ms
     from bins group by all order by 1""")
