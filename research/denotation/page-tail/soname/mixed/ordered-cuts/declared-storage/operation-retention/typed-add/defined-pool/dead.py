from pathlib import Path
import gzip,json,hashlib,sys,subprocess,os
d,s=map(Path,sys.argv[1:]);env=dict(os.environ,LEAN_PATH=str(d/'trial/lib'))
old='wxy123456789abcdefghijklmnopqrs1'.replace('e','x').replace('o','w').replace('u','z')
assert len(old)==32
store=old+'-unused-provider'
name='/nix/store/'+store+'/lib'
original=Path(json.loads((d/'cases.json').read_bytes())['36'])
def edit(src,flag,path):
 out=d/flag;out.write_bytes(b'sentinel')
 k=subprocess.run([s/'lean','--run',d/'Public.lean','--force-rpath','--set-rpath',path,'--output',out,src],env=env,capture_output=True,text=True)
 return out,{'exit':k.returncode,'error':k.stderr.strip(),'sha':hashlib.sha256(out.read_bytes()).hexdigest(),'path':path}
def scan(p):
 k=subprocess.run([d/'scanner',p,store],text=True,check=True,capture_output=True);return {'raw':p.read_bytes().count(old.encode()),'narMember':bool(k.stdout.strip())}
a,x=edit(original,'with-old',name)
b,y=edit(a,'without-old','$ORIGIN/../lib/'+('much-longer-than-the-old-entry/'*3))
t=d/'with-trailer';t.write_bytes(a.read_bytes()+b'RETAINED-TRAILER:'+old.encode());c,z=edit(t,'independent','$ORIGIN/../lib/'+('much-longer-than-the-old-entry/'*3))
r={'scanner':hashlib.sha256((d/'scanner').read_bytes()).hexdigest(),'seed':dict(x,read=scan(a)),'remove':dict(y,read=scan(b)),'trailer':dict(z,source=scan(t),read=scan(c),trailer=c.read_bytes().endswith(b'RETAINED-TRAILER:'+old.encode()))}
print(r);(d/'dead.json').write_text(json.dumps(r,indent=2))
