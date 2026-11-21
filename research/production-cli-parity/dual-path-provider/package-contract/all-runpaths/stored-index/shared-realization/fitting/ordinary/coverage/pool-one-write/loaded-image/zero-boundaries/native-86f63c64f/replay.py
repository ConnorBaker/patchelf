"""No-build native regression replay, using the single existing fixture source."""
from pathlib import Path
import argparse,hashlib,json,subprocess,sys,tarfile,tempfile
P=Path(__file__).resolve().parent
ap=argparse.ArgumentParser();ap.add_argument('selected',type=Path);ap.add_argument('corrected',type=Path);ap.add_argument('upstream',type=Path);ap.add_argument('--record',type=Path);a=ap.parse_args()
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
assert sha(a.selected)=='e723ae6fde2df65c01f859151ab1155215b98d8e2d99cda6cc013f151d8024ec'
assert sha(a.corrected)=='9e367fdcdb5183cdd289ae573e88d40444229c2ddd25ae2ae48602869d3f58ab'
assert sha(a.upstream)=='48efde6a0b19fe6d6f371f770f2a67323b5c656fdb0cc93ea1217b3903ab4261'
with tempfile.TemporaryDirectory(prefix='zero-native-replay-')as tmp:
 t=Path(tmp);(t/'inputs').mkdir();(t/'zero-fill.patch').write_bytes((P/'zero-fill.patch').read_bytes())
 with tarfile.open(P.parent.parent/'native-split-zero/fixture-inputs.tar.gz')as archive:
  assert sorted(archive.getnames())==['file-prefix.so','linked.so','spare.so','split.so'];archive.extractall(t/'inputs',filter='data')
 subprocess.run([sys.executable,str(P/'public.py'),str(a.selected),str(a.corrected),str(a.upstream),str(t)],check=True,capture_output=True)
 out=json.loads((t/'public.json').read_text());expected=json.loads((P/'public.json').read_text())
 def norm(x):
  if isinstance(x,dict):return {k:norm(v)for k,v in x.items()if k!='seconds'}
  if isinstance(x,list):return list(map(norm,x))
  return x
 assert norm(out)==norm(expected)
 if a.record:a.record.write_text(json.dumps(out,indent=2)+'\n')
print('24 normal CLI cases + whole2MiB dlopen arrays/getters/readback PASS')
