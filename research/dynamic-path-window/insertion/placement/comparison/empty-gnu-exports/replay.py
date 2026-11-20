"""Replay only the empty-GNU observer on an established coherent 4.36 parent.
This is not a rebuild or acceptance test of the complete public rehome caller.
"""
import argparse,pathlib,json,hashlib,os,subprocess,struct,tarfile
p=argparse.ArgumentParser(description=__doc__)
for k in ['lake','mathlib','imports','out']:p.add_argument('--'+k,type=pathlib.Path,required=True)
a=p.parse_args();here=pathlib.Path(__file__).resolve().parent;a.out.mkdir(parents=True,exist_ok=False);imp=a.out/'imports';imp.mkdir();src=a.out/'sources';src.mkdir();fixture=a.out/'fixtures';fixture.mkdir();repo=next(d for d in here.parents if (d/'.git').exists());sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest();env={k:os.environ[k] for k in ['HOME','PATH'] if k in os.environ};env['LEAN_PATH']=str(imp.resolve())
# Select only the actual unchanged ancestors; no old source-reverse clients are loaded.
anc=json.loads((here/'ancestor-artifacts.json').read_text())
for name,r in anc.items():
 f=a.imports/(name+'.olean');assert sha(f)==r['artifact_sha256'],name;(imp/f.name).symlink_to(f.resolve())
paths={'GNURoleQuery':repo/'research/dynamic-path-window/insertion/GNURoleQuery.lean','GNURetainedView':repo/'research/dynamic-path-window/insertion/placement/comparison/useful-public-insertion/sources/GNURetainedView.lean','EmptyGNUUseful':here/'sources/EmptyGNUUseful.lean','GNUEmptyMain':here/'sources/GNUEmptyMain.lean'}
for name,path in paths.items():
 target=src/path.name;target.write_bytes(path.read_bytes());cmd=[str(a.lake.resolve()),'env','lean','-DmaxHeartbeats=200000','-R',str(src),'-o',str(imp/(name+'.olean')),str(target)];r=subprocess.run(cmd,cwd=a.mathlib,env=env,capture_output=True,text=True);(a.out/(name+'.log')).write_text(r.stdout+r.stderr);assert r.returncode==0 and 'warning:' not in r.stdout+r.stderr,(name,r.stdout,r.stderr)
with tarfile.open(here/'fixtures.tar.gz') as t:
 for member in t.getmembers():
  assert member.isfile() and pathlib.Path(member.name).name==member.name
  (fixture/member.name).write_bytes(t.extractfile(member).read())
base=(fixture/'now.elf').read_bytes()
for name,at,fmt,value in [('nonzero-bucket',0x290,'<I',1),('nonzero-bloom',0x288,'<Q',2**64-1),('zero-dimensions',0x278,'<I',0)]:
 b=bytearray(base);struct.pack_into(fmt,b,at,value);(fixture/(name+'.elf')).write_bytes(b)
expected=json.loads((here/'controls.json').read_text());results=[]
for old in expected:
 name=old['case'];f=fixture/(name+'.elf');assert sha(f)==old['source_sha256'];r=subprocess.run([str(a.lake.resolve()),'env','lean','--run',str(src/'GNUEmptyMain.lean'),str(f)],cwd=a.mathlib,env=env,capture_output=True,text=True,timeout=90);result={'case':name,'source_sha256':sha(f),'exit':r.returncode,'stdout':r.stdout,'stderr':r.stderr};assert result==old,result;results.append(result);(a.out/'report.json').write_text(json.dumps(results,indent=2)+'\n');print(name,r.returncode,flush=True)
