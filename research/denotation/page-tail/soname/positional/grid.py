from pathlib import Path
import sys,json,subprocess,hashlib,os,struct,tempfile
w=Path(sys.argv[1]);label=sys.argv[2];tool=w/label;src=w/'duplicate';cases=[('set-soname','libsample.so'),('set-soname','sampled'),('set-soname','new'),('set-soname',''),('set-os-abi','Linux'),('set-os-abi','42'),('set-os-abi','GNU'),('set-os-abi','System V')]
sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest();s=[]
for n,(op,v) in enumerate(cases):
 dest=w/(label+str(n));dest.write_bytes(b'existing');dest.chmod(0o755)
 p=subprocess.run([tool,op,'--output',dest,v,src],capture_output=True,text=True);val=dest.read_bytes();row=dict(op=op,value=v,status=p.returncode,err=p.stderr,stdout=p.stdout,sha=sha(dest),size=len(val))
 if p.returncode==0:
  row['initial']=subprocess.run([dest],capture_output=True).returncode;row['glibc']=subprocess.run([sys.executable,'-IS','-c','import ctypes,sys;print(ctypes.c_ubyte.in_dll(ctypes.CDLL(sys.argv[1]),"sampled").value)',dest],capture_output=True,text=True).stdout.strip();row['ABI']=val[7];row['rows']=[x.split('[')[-1].split(']')[0] for x in subprocess.check_output(['readelf','-Wd',dest],text=True).splitlines() if '(SONAME)' in x];row['validate']=subprocess.run([w/'old','validate',dest],capture_output=True).returncode
 s.append(row);(w/(label+'.json')).write_text(json.dumps(s,indent=2));print(label,n,row.get('rows'),row.get('initial'),p.returncode,flush=True)
