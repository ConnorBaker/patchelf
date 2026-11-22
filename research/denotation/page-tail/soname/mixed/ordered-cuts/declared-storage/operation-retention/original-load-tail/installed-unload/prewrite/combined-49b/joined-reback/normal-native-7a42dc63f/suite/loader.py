from paired import *
import resource
resource.setrlimit(resource.RLIMIT_CORE,(0,0))
xs=load(o/'rpath.json.gz')['files'];rx=xs[14];src=Path(rx['path']);assert suite.digest(src)==rx['sha'];bash=Path(xs[2]['path']);w=d/'loader';w.mkdir();files={'source':src};m={}
for nm,binary in [('candidate',ed),('upstream',kit.REFERENCE),('e3ba',d/'e3ba'),('selected',selected)]:
 dest=w/nm;dest.write_bytes(b'sentinel');pr=sp.run([binary,'--force-rpath','--set-rpath','$ORIGIN/../lib','--output',dest,src],capture_output=True);m[nm]=dict(edit=pr.returncode,stderr=pr.stderr.decode(),sha=suite.digest(dest))
 if pr.returncode:assert dest.read_bytes()==b'sentinel';continue
 assert suite.digest(dest)==rx['commands'][nm]['sha'];dest.chmod(0o755);files[nm]=dest
for name,loader in files.items():
 rec=m.setdefault(name,{});rec['processes']={}
 for k,args in [('version',['--version']),('verify',['--verify',bash]),('actual',[bash,'--noprofile','--norc','-c','printf "BASH %s\\n" "$BASH_VERSION"; exit 43'])]:
  z=sp.run([loader,*args],capture_output=True,env={k:v for k,v in os.environ.items() if not k.startswith('LD_')},timeout=10);rec['processes'][k]=[z.returncode,z.stdout.decode(),z.stderr.decode()]
put('nix-loader.json',m);print({k:{n:v[0] for n,v in a.get('processes',{}).items()} for k,a in m.items()})
