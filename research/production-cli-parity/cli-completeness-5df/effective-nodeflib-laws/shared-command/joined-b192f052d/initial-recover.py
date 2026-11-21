from pathlib import Path
import tempfile,json,gzip,hashlib,shutil,tarfile,os,subprocess as sp
R=Path('/home/connorbaker/Packages/patchelf-lean-rebased');P=R/'research/production-cli-parity/cli-completeness-5df/effective-nodeflib-laws/shared-command/joined-42bfde9a0';D=Path(tempfile.mkdtemp(prefix='families-b192-',dir='/dev/shm'));Path('/dev/shm/path-families-current').write_text(str(D)+'\n');B=Path(Path('/dev/shm/batch-add-current').read_text().strip());a=json.load(gzip.open(B/'b192-main.gz'));L=D/'lower';L.mkdir();sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
for k,r in a.items():
 f=Path(k.replace('.','/')+'.lean');(L/f).parent.mkdir(parents=True,exist_ok=True);assert sha(B/'b192'/f)==r['source'],k;shutil.copyfile(B/'b192'/f,L/f)
 for ex,h in r['facets'].items():assert sha(B/'b192'/f.with_suffix(ex))==h,(k,ex);shutil.copyfile(B/'b192'/f.with_suffix(ex),L/f.with_suffix(ex))
 assert r['direct']=={n:a[n]['facets']['.olean'] for n in r['direct']},k
 (r:=r).update(deps=r['direct'],artifact=r['facets']['.olean']);del r['direct']
(D/'main.json.gz').write_bytes(gzip.compress(json.dumps(a,sort_keys=True).encode(),mtime=0));shutil.copyfile(B/'b192-main.gz',D/'native-main.json.gz');shutil.copyfile(B/'b192reverse.json',D/'native-reverse.json')
with tarfile.open(P/'sources.tar.gz') as t:
 for m in t:
  if m.name=='lower/Patchelf/Elf/PathRoleRequest.lean' or not m.name.startswith('lower/'):
   q=D/m.name;q.parent.mkdir(parents=True,exist_ok=True);q.write_bytes(t.extractfile(m).read())
for n in ['public','cache','retry']:shutil.copyfile(P/n/'bindings.json.gz',D/n/'bindings.json.gz')
for n in ['build.py','audit.py','focus.py']:shutil.copyfile(P/n,D/n)
shutil.copyfile(P/'lower.json.gz',D/'previous-lower.json.gz')
for n in ['retry-control.json','cost.json']:shutil.copyfile(P/n,D/('previous-'+n))
print(D,'copied verified native145 sources/facets/imports')
