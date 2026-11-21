import hashlib,subprocess,sys,os,pathlib,json
P=pathlib.Path; D=P(sys.argv[1]);E=D/'product/lean/.lake/build/bin/patchelf'; baseline=sys.argv[2];src=D/'up/tests/no-rpath-prebuild/no-rpath-i386'; rows=[]
def h(b):return hashlib.sha256(b).hexdigest()
for force in ([],['--force-rpath']):
 for k,extra,text in [('normal',[],'$ORIGIN/libs'),('keep',['--no-clobber-old-sections'],'$ORIGIN/libs'),('empty',[],''),('page8192',['--page-size','8192'],'$ORIGIN/libs'),('standalone',[],'$ORIGIN/libs')]:
  args=force+extra+(['--set-os-abi','gnu'] if k!='standalone' else [])+['--set-rpath',text];res=[]
  for e in [baseline,E]:
   dst=D/'focused-dest';dst.write_bytes(b'preserved-sentinel');dst.chmod(0o640)
   p=subprocess.run([e,*args,'--output',dst,src],capture_output=True)
   b=dst.read_bytes();res.append(dict(exit=p.returncode,stdout=p.stdout.hex(),stderr=p.stderr.decode(),size=len(b),mode=oct(dst.stat().st_mode&0o7777),sha=h(b)))
  rows.append(dict(args=args,equal=res[0]==res[1],both=res))
assert all(x['equal'] for x in rows)
(D/'focused.json').write_text(json.dumps(dict(original=h(src.read_bytes()),results=rows),indent=2)+'\n');print('10/10')
