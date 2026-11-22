from pathlib import Path
import subprocess,sys,hashlib,json,os,re,struct
w=Path(sys.argv[1]);rs=[]
for case,req in [('base','$ORIGIN/../lib/long-directory-name'),('nix','a'*256),('alias','a'*256)]:
 for extra in [[],['--debug'],['--no-sort'],['--page-size','4096'],['--page-size','16384'],['--page-size','65536']]:
  out=w/'flagctl';out.unlink(missing_ok=True)
  p=subprocess.run([w/'cli-runner',*extra,'--force-rpath','--set-rpath',req,'--output',out,w/'inputs'/case],capture_output=True,text=True,env=os.environ|{'RX_PRODUCT':'final'})
  r={'case':case,'req':req,'options':extra,'rc':p.returncode,'stderr':p.stderr}
  if not p.returncode:
   binary=out.read_bytes(); ph=struct.unpack_from('<Q',binary,32)[0];n=struct.unpack_from('<H',binary,56)[0]
   ls=[y for i in range(n) if (y:=struct.unpack_from('<II6Q',binary,ph+i*56))[0]==1]; old=w/'inputs'/case
   r.update(sha=hashlib.sha256(binary).hexdigest(),newAlign=ls[-1][-1],address=ls[-1][3],offset=ls[-1][2],size=len(binary),main=subprocess.run([out]).returncode,glibc=int(subprocess.check_output([sys.executable,'-IS','-c','import ctypes,sys;print(ctypes.c_ubyte.in_dll(ctypes.CDLL(sys.argv[1]),"sampled").value)',out])),valid=subprocess.run([w/'e464','validate',out]).returncode,rpath=subprocess.check_output([w/'e464','--print-rpath',out],text=True).rstrip('\n'),markerCount=binary.count(b'0123456789abcdfghijklmnpqrsvwxyz'))
  rs.append(r); (w/'flags.json').write_text(json.dumps(rs,indent=2))
  print(case,extra,p.returncode,r.get('newAlign'),r.get('main'),r.get('glibc'),flush=True)
