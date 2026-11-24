"""Summarize Projection.lean on the thirteen original GNU copy-matrix inputs."""
from collections import Counter
import gzip
import hashlib
import json
from pathlib import Path
import struct
import sys

root, report = map(Path, sys.argv[1:])
previous = json.load(gzip.open(Path(__file__).resolve().parents[2]/'gnu-packages/results.json.gz'))
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
ref = previous['runs']['upstream']['artifacts']
scores = {}
inputs = {}
for line in (root/'result.tsv').read_text().splitlines():
    role, filename, result = line.split('\t')
    f = root/filename
    h = sha(f)
    assert h == previous['inputs'][f.name]['sha256']
    control = ref[f.name]['copy']
    accepted = result == 'OK'
    expected = control['status'] == 0
    published = f.with_name(f.name+'.'+role)
    if accepted:
        assert published.read_bytes() == f.read_bytes()
    else:
        assert not published.exists()
    matched = accepted == expected and (accepted or control['stderr'].strip() == 'patchelf: '+result)
    scores.setdefault(role, Counter()).update(accepted=int(accepted), status_matches=int(accepted==expected), exact=int(matched))
    data = inputs.setdefault(f.name, dict(sha256=h, bytes=f.stat().st_size, upstream=control, projections={}))
    data['projections'][role] = result
    if accepted:
        assert data['sha256'] == sha(published)
for name in ['app.debug','dso.debug','system.debug']:
    b=(root/'cases'/name).read_bytes()
    assert b[4:6] == bytes([2,1])
    start=struct.unpack_from('<Q',b,32)[0]
    stride,count=struct.unpack_from('<HH',b,54)
    assert stride==56
    failed=[]
    for i in range(count):
        kind,_,offset,_,_,size,_,_=struct.unpack_from('<IIQQQQQQ',b,start+i*stride)
        if offset+size>len(b):
            failed.append(dict(ordinal=i,segment_type=kind,file_offset=offset,file_bytes=size))
    inputs[name]['program_extents_past_EOF']=failed
assert len(inputs)==13 and all(len(item['projections'])==6 for item in inputs.values())
rows={r:dict(c) for r,c in scores.items()}
result={'source':'6658adc34985872dab13803bcabe5ce8b6845590','reference':previous['runs']['upstream']['binary_sha256'],'summary':rows,'inputs':inputs}
report.write_bytes(gzip.compress((json.dumps(result,sort_keys=True,indent=2)+'\n').encode(),mtime=0))
print(rows)
