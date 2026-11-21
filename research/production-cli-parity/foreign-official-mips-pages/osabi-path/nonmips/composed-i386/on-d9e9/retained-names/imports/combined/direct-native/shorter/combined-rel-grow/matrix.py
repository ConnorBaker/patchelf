import hashlib,itertools,json,os,shutil,subprocess,sys,tempfile
from pathlib import Path
D=Path(sys.argv[1]).resolve()
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
q=json.loads((D/'expected/public.json').read_bytes());rows={};gs={}
with tempfile.TemporaryDirectory() as td:
 root=Path(td);lib=root/'rt/lib';lib.mkdir(parents=True);shutil.copy(D/'plain/ld-linux.so.2',lib/'ld-linux.so.2')
 for name,text,linux,force in itertools.product(['absent.so','versioned','libconsumer.so'],['.','$ORIGIN/libs'],[False,True],[False,True]):
  args=['--set-os-abi','Linux' if linux else 'SYSV']+(['--force-rpath'] if force else [])+['--set-rpath',text]
  src=D/'inputs'/name;srcsha=sha(src)
  for tag,editor in [('f664','previous'),('candidate','candidate')]:
   out=root/'output';out.write_bytes(b'sentinel\n');out.chmod(0o640)
   p=subprocess.run([D/editor,*args,'--output',out,src],capture_output=True);k=':'.join([name,text,str(linux),str(force),tag]);row=[p.returncode,sha(out),out.stat().st_size,p.stderr.decode().rstrip()];assert row==q[k],(k,row,q[k]);assert p.stdout==b'' and out.stat().st_mode&0o777==0o640; assert sha(src)==srcsha
   rows[k]=row
   if tag=='candidate' and name=='absent.so':
    pkg=root/'pkg';pkg.mkdir(); provider=pkg if text=='.' else pkg/'libs';provider.mkdir(exist_ok=True)
    shutil.copy2(out,pkg/'libconsumer.so');shutil.copy2(D/'inputs/libdep.so',provider/'libdep.so');shutil.copy2(D/'inputs/app',pkg/'app');(pkg/'app').chmod(0o755)
    def run():
     r=subprocess.run([D/'usr/bin/qemu-i386-static','-L',lib.parent,'-E','LD_DEBUG=bindings','./app'],cwd=pkg,capture_output=True,env={'LC_ALL':'C'})
     return [r.returncode,[v.split(':',1)[1].strip().replace(str(pkg),'PKG') for v in r.stderr.decode().splitlines() if 'libconsumer.so [0] to' in v and 'answer' in v],b'libdep.so: cannot open' in r.stderr]
    first=run();(provider/'libdep.so').unlink();after=run();assert first[0]==42 and len(first[1])==1 and (('libs/libdep.so' in first[1][0])==(text!='.'));assert after[0]==127 and after[2];gs[k]=[first,after];shutil.rmtree(pkg)
assert all(rows[k]==rows[k.replace(':candidate',':f664')] for k in rows if k.endswith(':candidate'))
(D/'matrix.json').write_text(json.dumps(dict(commands=rows,guests=gs,inputs={p.name:sha(p) for p in (D/'inputs').iterdir()}),sort_keys=True,indent=2))
