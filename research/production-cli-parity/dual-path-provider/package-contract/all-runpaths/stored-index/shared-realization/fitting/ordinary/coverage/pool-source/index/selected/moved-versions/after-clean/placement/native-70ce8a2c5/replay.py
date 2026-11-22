"""Matched normal native commands; source bytes and fresh-load consumers are independent inputs."""
import argparse, gzip, hashlib, json, os, stat, struct, subprocess as sp, tempfile, time
from pathlib import Path
sha=lambda b:hashlib.sha256(b).hexdigest()
HERE=Path(__file__).resolve().parent
p=argparse.ArgumentParser()
for n in ['native','selected','installed','result']:p.add_argument('--'+n,type=Path,required=True)
p.add_argument('--upstream',type=Path);p.add_argument('--small',type=Path);p.add_argument('--guest',type=Path,default=HERE.parent/'native.py');a=p.parse_args()
expected={'native':'d90c3369ad462f0039e070e06f583b048013151c24dee11e5adab1298004593c','selected':'5a55eeee92ded6f165c7e4ee74a17791fd50ed72b5aa29359b654f2f306a5342','upstream':'48efde6a0b19fe6d6f371f770f2a67323b5c656fdb0cc93ea1217b3903ab4261'}
for name in expected:
 if getattr(a,name):assert sha(getattr(a,name).read_bytes())==expected[name],name
plain=(a.small/'plain4096.so').read_bytes() if a.small else gzip.decompress((HERE.parent.parent/'one-import/plain.so.gz').read_bytes())
assert sha(plain)=='11b46f7d7fce2c167ddaeb0a953d20da9992ceb6a9781a36e2c023e9e1809e41'
moved=bytearray(plain);assert moved[3952]==24;moved[3952]=228
assert sha(moved)=='41318a83edf6a3e8983dc79c6a2a3f5f1d8b79feb89582d13639454b0eece27d'
source=a.installed.read_bytes();assert sha(source)=='e7808cb1d5adf241cb251ac0cb0f3b4497f404880aca38338126d740e64d567f'
loose=bytearray(source);struct.pack_into('<QQ',loose,0xff480,0x6ffffff0,0xf0068)
tight=bytearray(loose);tight[999555]=0xa5
blocked=bytearray(loose);blocked[999554]=0xa5
inputs={'installed':source,'loose':loose,'tight':tight,'blocked':blocked,'plain':plain,'moved':moved}
editors={'selected':a.selected,'native':a.native}
if a.upstream:editors['upstream']=a.upstream
request='$ORIGIN/../lib';results={};env={**os.environ,'LC_ALL':'C'}
with tempfile.TemporaryDirectory(prefix='patchelf-versym-commands-') as tmp:
 w=Path(tmp)
 for name,data in inputs.items():
  src=w/(name+'.so');src.write_bytes(data);byEditor={}
  for label,exe in editors.items():
   runs=[]
   for pre in [False,True]:
    out=w/(name+'-'+label+('-sentinel' if pre else '-fresh')+'.so')
    if pre:out.write_bytes(b'previous destination');out.chmod(0o640)
    start=time.monotonic();v=sp.run([exe,'--force-rpath','--set-rpath',request,'--output',out,src],env=env,capture_output=True,text=True,timeout=60)
    r={'exit':v.returncode,'stdout':v.stdout,'stderr':v.stderr,'seconds':time.monotonic()-start,'sentinel':pre}
    assert src.read_bytes()==data
    if label=='native':assert v.returncode==(1 if name=='blocked' else 0),(name,r)
    if label=='selected':assert v.returncode==(0 if name in ['installed','plain'] else 1),(name,r)
    if v.returncode:
     assert out.read_bytes()==b'previous destination' if pre else not out.exists()
     if pre:assert stat.S_IMODE(out.stat().st_mode)==0o640
    else:
     r['outputSHA']=sha(out.read_bytes());r['bytes']=out.stat().st_size
     read=sp.run([a.native,'--print-rpath',out],capture_output=True,text=True,check=True);assert read.stdout==request+'\n'
     sp.run([a.native,'validate',out],capture_output=True,check=True)
     if label!='upstream':
      if name in ['plain','moved']:
       load=sp.run(['python3','-c','import ctypes,os,resource,sys;resource.setrlimit(resource.RLIMIT_CORE,(0,0));print(ctypes.CDLL(sys.argv[1],mode=os.RTLD_NOW).probe())',out],capture_output=True,text=True,timeout=30)
       assert load.returncode==0 and load.stdout=='42\n',(name,r,load.stderr)
      else:
       load=sp.run(['python3',a.guest,out],capture_output=True,text=True,timeout=30);assert load.returncode==0,(name,r,load.stderr)
      r['freshLoad']=load.stdout
    runs.append(r)
   byEditor[label]=runs
  if name in ['installed','plain']:assert byEditor['native'][0]['outputSHA']==byEditor['selected'][0]['outputSHA']
  results[name]={'sourceSHA':sha(data),'sourceBytes':len(data),'editors':byEditor}
a.result.write_text(json.dumps({'request':request,'binaries':{k:sha(v.read_bytes())for k,v in editors.items()},'cases':results},indent=2)+'\n')
print('PASS six sources, fresh/sentinel outcomes, normal readback and fresh native execution')
