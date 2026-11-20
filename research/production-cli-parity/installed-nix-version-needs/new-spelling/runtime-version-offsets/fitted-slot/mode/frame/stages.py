from pathlib import Path
import os,hashlib,sys,subprocess,json
d,editor,out=map(Path,sys.argv[1:]);out.mkdir()
for name in ['providers','old','alternate']:(out/name).symlink_to(d/name)
source=out/'source.so';source.write_bytes((d/'store.so').read_bytes()+b'/TRUE TRAILER')
cases={'before-invalid-abi':['--set-os-abi','Mars'], 'before-stack':['--set-execstack'], 'after-debug':['--add-debug-tag'],'after-nodeflib':['--no-default-lib'],'after-add-present':['--add-needed','libhiapi.so'],'after-add-missing':['--add-needed','libDoesNotExist.so'],'after-clear-absent':['--clear-symbol-version','xxx'],'before-same-abi':['--set-os-abi','System V'],'print-before-invalid':['--print-os-abi','--set-os-abi','Mars']}
def run(args,env=None):
 p=subprocess.run(args,capture_output=True,text=True,env=env);return [p.returncode,p.stdout,p.stderr]
rows={}
for key,opts in cases.items():
 dest=out/(key+'.so');dest.write_bytes(b'SENTINEL');r=run([editor,*opts,'--force-rpath','--set-rpath','$ORIGIN/providers','--output',dest,source])
 b=dest.read_bytes();row={'cmd':r,'source':hashlib.sha256(source.read_bytes()).hexdigest(),'sha':hashlib.sha256(b).hexdigest(),'size':len(b),'sentinel':b==b'SENTINEL'}
 if r[0]==0:
  row.update(trailer=b.endswith(b'/TRUE TRAILER'),guest=run([sys.executable,'-c','import ctypes,sys;d=ctypes.CDLL(sys.argv[1]);print(d.answer(),d.second_need())',dest],{**os.environ,'LD_LIBRARY_PATH':str(out/'alternate')}),abi=b[7],readelf=run(['readelf','-dW',dest])[1].replace(str(dest),'FILE'))
 rows[key]=row
(out/'result.json').write_text(json.dumps(rows,indent=2))
