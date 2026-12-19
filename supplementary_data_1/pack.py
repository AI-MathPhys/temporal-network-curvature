"""Convert validated UTF-8 tables into typed matrices for the workbook writer."""
import csv, json, sys
from pathlib import Path
schema=list(csv.DictReader(open('data_dictionary.csv',encoding='utf8')))
def scalar(value,typ):
    if not value:return None
    if typ=='Flag':
        assert value in ['True','False']
        return value=='True'
    if typ=='Integer':return int(float(value))
    if typ=='Number':return float(value)
    return value
def matrices():
    for n in dict.fromkeys(i['sheet_name'] for i in schema):
        if n.startswith('00'):continue
        rows=csv.reader(Path(n[3:].lower()+'.csv').open(encoding='utf8',newline=''))
        header=next(rows)
        fields=[i for i in schema if i['sheet_name']==n]
        assert header==[i['column_name'] for i in fields]
        yield n,[header]+[[scalar(v,i['data_type']) for v,i in zip(r,fields,strict=True)] for r in rows]
if __name__=='__main__':
    sys.stdout.buffer.write(json.dumps(dict(matrices()),ensure_ascii=False,allow_nan=False).encode('utf8'))
