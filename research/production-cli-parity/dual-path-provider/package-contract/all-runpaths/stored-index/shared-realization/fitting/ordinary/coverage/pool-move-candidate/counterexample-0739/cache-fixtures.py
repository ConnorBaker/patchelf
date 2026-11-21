import runpy,struct,subprocess,json,hashlib,time
from pathlib import Path
S=Path(__file__).resolve().parent;m=runpy.run_path(str(S/'pure-evidence/Independent.py'));secs=m['sections']
b=(S/'cached-zstd.so').read_bytes();h=dict(secs(b))[b'.note.nixos.ldcache'];payload=b[h[4]:h[4]+h[5]];assert len(payload)==100
source=S/'inputs/libzstd.so.1.5.7';renamed=S/'cache-sections-base'
subprocess.run(['objcopy','--rename-section','.eh_frame_hdr=.note.nixos.ldcache',source,renamed],capture_output=True,check=True)
b=bytearray(renamed.read_bytes());ss=secs(b);i,h=next((i,h)for i,(n,h)in enumerate(ss)if n==b'.note.nixos.ldcache');so=struct.unpack_from('<Q',b,40)[0];sz=struct.unpack_from('<H',b,58)[0]
b[h[4]:h[4]+100]=payload
struct.pack_into('<I',b,so+i*sz+4,7);struct.pack_into('<Q',b,so+i*sz+32,100);struct.pack_into('<Q',b,so+i*sz+48,4)
(S/'cache-section-only').write_bytes(b)
ph=struct.unpack_from('<Q',b,32)[0];stride,n=struct.unpack_from('<HH',b,54)
k,= [k for k in range(n)if struct.unpack_from('<I',b,ph+k*stride)[0]==0x6474e550]
struct.pack_into('<IIQQQQQQ',b,ph+k*stride,4,4,h[4],h[3],h[3],100,100,4)
(S/'cache-mapped-owned').write_bytes(b)
subprocess.run(['objcopy','--rename-section','.note.nixos.ldcache=.cache-note',S/'cache-mapped-owned',S/'cache-mapped-unnamed'],capture_output=True,check=True)
r={}
for label in ['cache-section-only','cache-mapped-owned','cache-mapped-unnamed']:
 src=S/label;r[label]={'sourceSHA':hashlib.sha256(src.read_bytes()).hexdigest(),'runs':{}}
 for tag,exe in [('old',S/'baseline'),('candidate',S/'product/lean/.lake/build/bin/patchelf')]:
  out=S/(label+'.'+tag);out.write_bytes(b'sentinel');out.chmod(0o640);t=time.monotonic();p=subprocess.run([exe,'--force-rpath','--set-rpath','$ORIGIN/../lib','--output',out,src],capture_output=True,text=True,timeout=30)
  r[label]['runs'][tag]={'exit':p.returncode,'seconds':time.monotonic()-t,'stderr':p.stderr,'sentinel':out.read_bytes()==b'sentinel','sha':hashlib.sha256(out.read_bytes()).hexdigest()}
 print(label,r[label]['runs'])
(S/'cache-variants.json').write_text(json.dumps(r,indent=2)+'\n')
