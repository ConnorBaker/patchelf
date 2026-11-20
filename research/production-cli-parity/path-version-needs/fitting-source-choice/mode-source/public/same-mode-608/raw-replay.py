from pathlib import Path
import os,subprocess,json,hashlib,shutil
import argparse
p=argparse.ArgumentParser()
for key in ['sdk','imports','native','fixtures','stage']:p.add_argument('--'+key,type=Path,required=True)
a=p.parse_args();D=a.stage.resolve();D.mkdir(parents=True,exist_ok=True);S=a.sdk.resolve();E=a.native.resolve();P=Path(__file__).resolve().parent.parent/'shared-modes/diagnostics';proofLeaf=Path(__file__).resolve().parent/'diagnostics/RawSlotCase.lean';env=dict(os.environ,LEAN_PATH=str(a.imports.resolve()),PATH=str(S/'bin')+':'+os.environ['PATH']);env.pop('LD_LIBRARY_PATH',None);H=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();assert H(E)=='0ee901070dc593fc4643fd123315b88bb20fd49199c515b0d7c405102bbf6c1b';key=b'sdfjjsa4m5m5pddbg7qqd7zymszfpnm3';results=[]
for mode,tag in [('ordinary',29),('forced',15)]:
 root=D/'raw-controls'/mode;root.mkdir(parents=True,exist_ok=True)
 for directory,donor in [('providers','libhiapi-source.so'),('alternate','libhiapi-alternate.so')]:
  (root/directory).mkdir(exist_ok=True);shutil.copyfile(a.fixtures/donor,root/directory/'libhiapi.so')
 src=root/'source.so';r=subprocess.run([S/'bin/lean','--run',P/'CrossSource.lean',a.fixtures/'forced-1-store.so',src,str(tag)],env=env,capture_output=True,text=True);assert r.returncode==0,(r.stdout,r.stderr)
 before=H(src);proof=root/'proof.so';out=root/'native.so';text='$ORIGIN/alternate';r=subprocess.run([S/'bin/lean','--run',proofLeaf,mode,text,key.decode(),proof,src],env=env,capture_output=True,text=True);assert r.returncode==0,(r.stdout,r.stderr)
 n=subprocess.run([E,*(['--force-rpath']if mode=='forced'else[]),'--set-rpath',text,'--output',out,src],env=env,capture_output=True,text=True);assert n.returncode==0,(n.stdout,n.stderr);assert proof.read_bytes()==out.read_bytes();assert key in src.read_bytes()and key not in out.read_bytes();assert H(src)==before
 loads=[]
 for label,file in [('source',src),('native',out),('proof',proof)]:
  load=subprocess.run(['python3','-c','import ctypes,sys;d=ctypes.CDLL(sys.argv[1]);print(d.answer(),d.second_need())',file],env=env,capture_output=True,text=True);assert load.returncode==0 and load.stdout==('35 99\n'if label=='source'else'71 99\n'),(label,load.stdout,load.stderr);loads.append({'role':label,'stdout':load.stdout})
 results.append({'mode':mode,'sourceSha':before,'outputSha':H(out),'sourceReference':True,'outputReference':False,'key':key.decode(),'qualifier':r.stdout,'exact':True,'loads':loads})
(D/'raw-controls/results.json').write_text(json.dumps(results,indent=2));print('PASS both same-tag changed literal observedCommand, exact native, old raw key absent, loads6')
