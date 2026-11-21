"""Matched native comparison from immutable by-value fixtures; no compilation."""
from pathlib import Path
import argparse,gzip,hashlib,json,subprocess,sys,tempfile
P=Path(__file__).resolve().parent
ap=argparse.ArgumentParser();ap.add_argument('selected',type=Path);ap.add_argument('candidate',type=Path);ap.add_argument('--record',type=Path);a=ap.parse_args()
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
assert sha(a.selected)=='e723ae6fde2df65c01f859151ab1155215b98d8e2d99cda6cc013f151d8024ec'
assert sha(a.candidate)=='a2daa4e6799acfec58d5635b9e6b0752904c3fd1ec09df0636fcd6f1750f6fec'
with tempfile.TemporaryDirectory(prefix='onepool-public-replay-')as tmp:
 t=Path(tmp);(t/'cases').mkdir();(t/'single.patch').write_bytes((P/'single.patch').read_bytes())
 for p in (P/'fixtures').glob('*.gz'):(t/'cases'/p.stem).write_bytes(gzip.decompress(p.read_bytes()))
 subprocess.run([sys.executable,str(P/'public.py'),str(a.selected),str(a.candidate),str(t)],check=True)
 out=json.loads((t/'public.json').read_text());expected=json.loads((P/'public.json').read_text())
 def norm(x):
  if isinstance(x,dict):return {k:norm(v)for k,v in x.items()if k!='seconds'}
  if isinstance(x,list):return list(map(norm,x))
  return x
 assert norm(out)==norm(expected)
 if a.record:a.record.write_text(json.dumps(out,indent=2)+'\n')
print('8 original sources x literal/counted x selected/candidate: exact frozen outcomes and observations PASS')
