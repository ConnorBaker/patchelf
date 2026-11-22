from pathlib import Path
import os,sys,subprocess,hashlib,shutil,json,time,zipfile,re,resource,struct
w=Path(sys.argv[1]).resolve();mod=sys.argv[2]
resource.setrlimit(resource.RLIMIT_CORE,(0,0))
env=os.environ|{'RX_PRODUCT':mod};control=w/'cli-runner';dst=w/(mod+'-full');dst.mkdir(exist_ok=True)
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
results=[]; text='$ORIGIN/../lib/long-directory-name';mark='0123456789abcdfghijklmnpqrsvwxyz'
def command(argv): return subprocess.run(argv,capture_output=True,text=True,env=env,timeout=120)
for name in ['base','nix','alias','zip.elf','unique.elf','named-dead','named-live','early-dead','early-live','octet-dead','octet-live','cache-object-alias']:
 src=w/'inputs'/name;source=sha(src)
 for n in ([34,256] if name in ['base','zip.elf','unique.elf'] else [68,256] if name in ['nix','alias'] else [34]):
  req='a'*256 if n==256 else text*(n//34);out=dst/(name+'-'+str(n));out.write_bytes(b'existing destination');out.chmod(0o755)
  start=time.monotonic();proc=command([control,'--force-rpath','--set-rpath', req,'--output',out,src]);wall=time.monotonic()-start
  row=dict(source=source,name=name,request=req,exit=proc.returncode,msg=proc.stderr.strip(),destination=sha(out),size=out.stat().st_size,wall=wall)
  if proc.returncode==0:
   b=out.read_bytes();s=src.read_bytes()
   # These inputs have only ELF64 little-endian headers; find end of all old wire owners for the bare EOF check.
   ph,sh=struct.unpack_from('<QQ',s,32);phw,nn,shw,ns=struct.unpack_from('<4H',s,54);ends=[64,ph+phw*nn,sh+shw*ns]
   for i in range(ns):
    shdr=struct.unpack_from('<II4Q',s,sh+shw*i)
    if shdr[1] not in (0,8):ends.append(shdr[4]+shdr[5])
   for i in range(nn):
    pr=struct.unpack_from('<II6Q',s,ph+phw*i)
    if pr[0]:ends.append(pr[2]+pr[5])
   suffix=s[max(ends):]
   lib='import ctypes,sys; l=ctypes.CDLL(sys.argv[1]); print(ctypes.c_ubyte.in_dll(l,"sampled").value);'
   if name.startswith('octet-') or name=='cache-object-alias':lib+=' print(ctypes.c_ubyte.in_dll(l,"octet").value)'
   dl=command([sys.executable,'-IS','-c',lib,out])
   cachePresent= '.note.nixos' in command(['readelf','-SW',out]).stdout
   row|=dict(exec=command([out]).returncode,glibc=dl.stdout.strip(),dlerr=dl.stderr.strip(),markerCount=b.count((mark if name not in ['base','zip.elf','unique.elf'] else '/original/long').encode()),rawNixMarkerCount=b.count(mark.encode()),rpath=re.findall(r'\((RPATH|RUNPATH)\).*?\[(.*?)\]',command(['readelf','-Wd',out]).stdout),soname=command([w/'e464','--print-soname',out]).stdout.strip(),valid=command([w/'e464','validate',out]).returncode,cachePresent=cachePresent,oldSuffixLength=len(suffix),endsWithOld=suffix==b[-len(suffix):] if suffix else True,suffixOccurrences=b.count(suffix) if suffix else None,sampleAtOld=b[2048],oldSampleAtOld=s[2048])
   if name in ['zip.elf','unique.elf']:
    row['zipapp']=command([sys.executable,'-IS',out]).stdout.strip();row['uniqueMarkerCount']=b.count(b'__ANCHOR_898d42__')
  assert sha(src)==source
  results.append(row)
  print(name,n,proc.returncode,row.get('exec'),row.get('glibc'),row.get('markerCount'),row.get('cachePresent'),row.get('zipapp'),row.get('suffixOccurrences'),row.get('msg'),flush=True)
  (w/(mod+'-full.json')).write_text(json.dumps(results,indent=2)+'\n')
