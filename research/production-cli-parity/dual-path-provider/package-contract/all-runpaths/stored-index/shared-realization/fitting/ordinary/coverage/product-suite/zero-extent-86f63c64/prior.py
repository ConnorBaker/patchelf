"""Run historical watch/ordering and cache controls using f2c and the corrected executable."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile

def digest(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()

def normalize(obj):
    if isinstance(obj, dict):
        return {k:normalize(v) for k,v in obj.items() if k != 'seconds'}
    if isinstance(obj, list):
        return list(map(normalize, obj))
    return obj

p=argparse.ArgumentParser(description=__doc__)
p.add_argument('coverage', type=Path)
p.add_argument('selected', type=Path)
p.add_argument('candidate', type=Path)
p.add_argument('report', type=Path)
a=p.parse_args()
old='e723ae6fde2df65c01f859151ab1155215b98d8e2d99cda6cc013f151d8024ec'
new='9e367fdcdb5183cdd289ae573e88d40444229c2ddd25ae2ae48602869d3f58ab'
assert digest(a.selected)==old and digest(a.candidate)==new
grid=a.coverage/'pool-one-write/native-69805713e'
cache=a.coverage/'pool-move-candidate'
frozen=json.loads((grid/'public.json').read_text())['cases']
with tempfile.TemporaryDirectory(prefix='zero-prior-effects-') as t:
    w=Path(t)
    cases=w/'cases';cases.mkdir()
    for file in (grid/'fixtures').glob('*.gz'):
        (cases/file.stem).write_bytes(gzip.decompress(file.read_bytes()))
    (w/'single.patch').write_bytes((grid/'single.patch').read_bytes())
    subprocess.run([sys.executable,grid/'public.py',a.selected,a.candidate,w],check=True)
    result=json.loads((w/'public.json').read_text())['cases']
    for name,row in result.items():
        assert row['sourceSHA']==frozen[name]['sourceSHA'] and row['source']==frozen[name]['source']
        for kind,pair in row['runs'].items():
            assert normalize(pair['selected'])==normalize(frozen[name]['runs'][kind]['selected'])
            assert normalize(pair['selected'])==normalize(pair['oneWrite']), (name,kind)
            pair['corrected']=pair.pop('oneWrite')
    cachefile=cache/'cache-replay.py'
    code=cachefile.read_text().replace('e09d100b03777b23a00b6370dd4ac800b8bbfdc07adf88f90945799aa7f40cbd',new).replace('24c5d45c323c4708c37ae4f0d29211352d25c00e5406c436d95a7b0a8ee3e768',old)
    sys.argv=[str(cachefile),str(a.candidate),str(a.selected),'--record',str(w/'cache.json')]
    exec(compile(code,str(cachefile),'exec'),dict(__name__='__main__',__file__=str(cachefile)))
    cacheResults=json.loads((w/'cache.json').read_text())
    oldCache=json.loads((a.coverage/'fallback-concision/normal-native/cache.json').read_text())
    for key,row in cacheResults.items():
        assert row['sourceSHA']==oldCache[key]['sourceSHA']
        assert row['runs']['candidate']==oldCache[key]['runs']['candidate']
    a.report.write_bytes(gzip.compress(json.dumps({'matrix':normalize(result),'cache':cacheResults},sort_keys=True).encode(),mtime=0))
