"""Replay the ordinary 3x3 commands and the source-frame proof against the bound normal build."""
import argparse, gzip, hashlib, importlib, json, os, shutil, struct, subprocess as sp, sys, tempfile
from pathlib import Path
q=argparse.ArgumentParser()
for key in ['repo','sdk','lean','before','after']:q.add_argument('--'+key,required=True,type=Path)
a=q.parse_args(); repo,sdk,lean,before,after=[getattr(a,k).resolve() for k in ['repo','sdk','lean','before','after']]
packet=Path(__file__).resolve().parent; root='research/production-cli-parity/dual-path-provider/'
rev='b6d4423daa2fb6c9619bf4cb11d82c07f90cf8fe'; sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
with tempfile.TemporaryDirectory(prefix='interp-wire-replay-')as tmp:
 d=Path(tmp);sys.path.insert(0,tmp);sys.dont_write_bytecode=True
 for n in ['replay','alias_sequence','retag_section_names','interpreter_geometry']:
  (d/(n+'.py')).write_bytes(sp.check_output(['git','-C',repo,'show',rev+':'+root+n+'.py']))
 c=importlib.import_module('interpreter_geometry')
 for e,record in [(before,'old-geometry.json'),(after,'new-geometry.json')]:
  data=json.loads(sp.check_output([sys.executable,d/'interpreter_geometry.py',e]));assert data==json.loads((packet/record).read_text())
 inputs=d/'inputs';inputs.mkdir();src=inputs/'app.c';src.write_text('int main(void) { return 42; }\n')
 c.compile_c(src,inputs/'original','-Wl,--dynamic-linker,'+c.ORIGINAL_LOADER,'-Wl,-rpath,$ORIGIN','-Wl,--enable-new-dtags','-Wl,--spare-dynamic-tags=5')
 orig=(inputs/'original').read_bytes();assert hashlib.sha256(orig).hexdigest()==data['source_sha256']
 off,stride,_,rows,_,names=c.sections(orig);start,length=rows[names.index(b'.dynamic')][4:6]
 for label,k in [('ordinary',None),('empty',0),('occupied',1)]:
  b=bytearray(orig)
  if k is not None:struct.pack_into('<QQ',b,off+stride*names.index(b'.comment')+24,start+length-1,k)
  f=inputs/label;f.write_bytes(b)
  for e in [before,after]:
   out=d/'identity';out.write_bytes(b'unpublished');sp.run([e,'--set-interpreter',c.ORIGINAL_LOADER,'--output',out,f],check=True)
   assert out.read_bytes()==b
 env={**os.environ,'LEAN_PATH':os.pathsep.join(map(str,[d,lean/'.lake/build/lib/lean',lean/'.lake/packages/Cli/.lake/build/lib/lean'])),'PATH':str(sdk)+os.pathsep+os.environ['PATH']}
 graph=json.load(gzip.open(packet/'bindings.json.gz'))
 for file,digest in graph['artifacts'].items():assert sha(lean/file)==digest,file
 for n in ['WireFrame','HeaderFrame','WireCases']:
  f=n+'.lean'; shutil.copyfile(packet/f,d/f)
  if n!='WireCases':
   sp.run([sdk/'lean','-DwarningAsError=true','-o',n+'.olean',f],cwd=d,env=env,check=True)
   sp.run([sdk/'leanchecker',n],cwd=d,env=env,check=True)
  else:assert sp.check_output([sdk/'lean','-DwarningAsError=true',f],cwd=d,env=env)==(packet/'wirecases.log').read_bytes()
 print('18 edited invocations, 6 identities, 2 kernels and 3 wire-source decisions passed')
