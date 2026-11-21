"""Reproduce actual cache-reader boundaries; supplied normal binaries, no builds."""
import argparse,hashlib,json,runpy,struct,subprocess,tempfile
from pathlib import Path
H=Path(__file__).resolve().parent
p=argparse.ArgumentParser();p.add_argument('candidate',type=Path);p.add_argument('baseline',type=Path)
p.add_argument('--counterexample',type=Path);p.add_argument('--source',type=Path,default=Path.home()/'.mamba/envs/handheld/lib/libzstd.so.1.5.7');p.add_argument('--record',type=Path)
a=p.parse_args();a.candidate=a.candidate.resolve();a.baseline=a.baseline.resolve()
if a.counterexample:a.counterexample=a.counterexample.resolve()
sha=lambda b:hashlib.sha256(b).hexdigest()
assert sha(a.candidate.read_bytes())=='e09d100b03777b23a00b6370dd4ac800b8bbfdc07adf88f90945799aa7f40cbd'
assert sha(a.baseline.read_bytes())=='24c5d45c323c4708c37ae4f0d29211352d25c00e5406c436d95a7b0a8ee3e768'
if a.counterexample:assert sha(a.counterexample.read_bytes())=='01a64f02278ec3c2155dee63905855a9492d723ed3c46222b0312e82835fc399'
section=runpy.run_path(str(H/'Independent.py'))['sections'];report={}
with tempfile.TemporaryDirectory(prefix='ordinary-cache-boundary-')as tmp:
 s=Path(tmp);source=s/'original';source.write_bytes(a.source.read_bytes())
 assert sha(source.read_bytes())==json.loads((H/'focused.json').read_text())['cases'][0]['sourceSHA']
 cache=s/'real-built-cache'
 subprocess.run([a.baseline,'--build-resolution-cache','--output',cache,source],check=True,capture_output=True)
 b=cache.read_bytes();h=dict(section(b))[b'.note.nixos.ldcache'];payload=b[h[4]:h[4]+h[5]]
 assert len(payload)==100 and b'NixOS\0'in payload and b'?$ORIGIN/\0'in payload
 renamed=s/'renamed'
 subprocess.run(['objcopy','--rename-section','.eh_frame_hdr=.note.nixos.ldcache',source,renamed],check=True,capture_output=True)
 b=bytearray(renamed.read_bytes());i,h=next((i,h)for i,(n,h)in enumerate(section(b))if n==b'.note.nixos.ldcache')
 so=struct.unpack_from('<Q',b,40)[0];sz=struct.unpack_from('<H',b,58)[0]
 b[h[4]:h[4]+100]=payload
 struct.pack_into('<I',b,so+i*sz+4,7);struct.pack_into('<Q',b,so+i*sz+32,100);struct.pack_into('<Q',b,so+i*sz+48,4)
 (s/'section-only').write_bytes(b)
 ph=struct.unpack_from('<Q',b,32)[0];stride,n=struct.unpack_from('<HH',b,54)
 k,=[k for k in range(n)if struct.unpack_from('<I',b,ph+k*stride)[0]==0x6474e550]
 struct.pack_into('<IIQQQQQQ',b,ph+k*stride,4,4,h[4],h[3],h[3],100,100,4)
 (s/'mapped-owned').write_bytes(b)
 subprocess.run(['objcopy','--rename-section','.note.nixos.ldcache=.cache-note',s/'mapped-owned',s/'mapped-unnamed'],check=True,capture_output=True)
 for label in ['section-only','mapped-owned','mapped-unnamed','real-built-cache']:
  src=s/label;original=src.read_bytes();assert subprocess.run([a.candidate,'validate',src],capture_output=True).returncode==0
  result={}
  for key,exe in [('baseline',a.baseline),('candidate',a.candidate)]+([('counterexample',a.counterexample)]if a.counterexample else []):
   out=s/(label+'.'+key);out.write_bytes(b'sentinel');out.chmod(0o640)
   p=subprocess.run([exe,'--force-rpath','--set-rpath','$ORIGIN/../lib','--output',out,src],capture_output=True,text=True,timeout=30)
   data=out.read_bytes();result[key]={'exit':p.returncode,'stderr':p.stderr.replace(str(s),'<stage>'),'sha':sha(data),'sentinel':data==b'sentinel'}
   if label!='real-built-cache'and key=='counterexample':
    assert p.returncode==0
    h2=dict(section(data)).get(b'.note.nixos.ldcache')or dict(section(data))[b'.cache-note']
    assert data[h2[4]:h2[4]+h2[5]]==payload
  assert result['candidate']==result['baseline']
  assert result['candidate']['exit']==(0 if label=='real-built-cache'else 1)
  assert src.read_bytes()==original
  report[label]={'sourceSHA':sha(original),'runs':result}
 if a.record:a.record.write_text(json.dumps(report,indent=2)+'\n')
print('3 source-valid cache boundaries and real cache-built prior success PASS')
