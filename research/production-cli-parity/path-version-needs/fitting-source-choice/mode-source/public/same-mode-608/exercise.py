#!/usr/bin/env python3
"""Finite literal proof/native replay; no production build and no whole suite."""
from pathlib import Path
import argparse,gzip,json,hashlib,os,subprocess,shutil
p=argparse.ArgumentParser();p.add_argument('--sdk',type=Path,required=True);p.add_argument('--imports',type=Path,required=True);p.add_argument('--native',type=Path,required=True);p.add_argument('--stage',type=Path,required=True);a=p.parse_args();here=Path(__file__).resolve().parent.parent/'shared-modes';D=a.stage.resolve();D.mkdir(parents=True,exist_ok=True);H=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();assert H(a.native)=='0ee901070dc593fc4643fd123315b88bb20fd49199c515b0d7c405102bbf6c1b';env=dict(os.environ,LEAN_PATH=str(a.imports.resolve()),PATH=str(a.sdk.resolve()/'bin')+':'+os.environ['PATH']);env.pop('LD_LIBRARY_PATH',None)
for name,raw in json.loads(gzip.decompress((here/'fixture-bytes.json.gz').read_bytes())).items():(D/name).write_bytes(bytes.fromhex(raw))
def lean(leaf,*args):
 r=subprocess.run([a.sdk/'bin/lean','--run',here/'diagnostics'/leaf,*map(str,args)],env=env,text=True,capture_output=True);assert r.returncode==0,(r.stdout,r.stderr);return r.stdout
cases=[]
# Same original corpus, singleton opposite mode, actual source-dependent constructor.
for mode in ['forced','ordinary']:
 pure=D/(mode+'-pure');native=D/(mode+'-native');pure.mkdir(exist_ok=True);native.mkdir(exist_ok=True);files=sorted(D.glob(mode+'-*.so'));assert len(files)==15
 log=lean('ModeCases.lean',mode,pure,*files);assert log.count('"qualified"')==11 and log.count('"declined"')==4
 for src in files:
  out=native/src.name;out.write_bytes(b'sentinel');before=H(src);args=(['--force-rpath']if mode=='forced'else[])+['--set-rpath','$ORIGIN/providers','--output',str(out),str(src)];r=subprocess.run([a.native,*args],env=env,text=True,capture_output=True);q=pure/src.name
  if q.exists():assert r.returncode==0 and q.read_bytes()==out.read_bytes()
  else:assert r.returncode!=0 and out.read_bytes()==b'sentinel'
  assert H(src)==before;cases.append({'mode':mode,'inputSha':before,'qualified':q.exists(),'exit':r.returncode,'exact':q.exists()and q.read_bytes()==out.read_bytes()})
# Actual loaded versioned provider choice, with LD_LIBRARY_PATH removed.
loads=[]
for mode in ['forced','ordinary']:
 root=D/('provider-'+mode);root.mkdir(exist_ok=True)
 for name,donor in [('providers','libhiapi-source.so'),('alternate','libhiapi-alternate.so')]:
  (root/name).mkdir(exist_ok=True);shutil.copyfile(D/donor,root/name/'libhiapi.so')
 src=root/'source.so';shutil.copyfile(D/(mode+'-5-moved.so'),src);text='$ORIGIN/alternate';proof=root/'proof.so';out=root/'native.so';assert '"qualified"'in lean('RequestCase.lean',mode,text,proof,src)
 r=subprocess.run([a.native,*(['--force-rpath']if mode=='forced'else[]),'--set-rpath',text,'--output',out,src],env=env,capture_output=True,text=True);assert r.returncode==0 and proof.read_bytes()==out.read_bytes()
 for role,f in [('source',src),('native',out),('proof',proof)]:
  r=subprocess.run(['python3','-c','import ctypes,sys;d=ctypes.CDLL(sys.argv[1]);print(d.answer(),d.second_need())',f],env=env,text=True,capture_output=True);assert r.returncode==0 and r.stdout==('35 99\n'if role=='source'else'71 99\n');loads.append({'mode':mode,'role':role,'sha':H(f),'stdout':r.stdout})
(D/'results.json').write_text(json.dumps({'cases':cases,'loads':loads},indent=2));print('PASS source qualifications22/refusals8, exact native22, live loads6; 2x2 cross observations archived separately')
