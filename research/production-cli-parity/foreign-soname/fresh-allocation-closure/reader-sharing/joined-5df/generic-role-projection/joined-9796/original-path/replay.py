"""Rebuild the original-source RUNPATH theorem and replay ten ordinary AArch64 apt controls."""
import argparse, concurrent.futures, gzip, hashlib, json, os, resource, shutil, subprocess
from pathlib import Path

packet = Path(__file__).resolve().parent
ap = argparse.ArgumentParser(description=__doc__)
for name in ('production','shared-stage','sdk','apt','provider','out'):
    ap.add_argument('--'+name,type=lambda s: Path(s).resolve(),required=True)
a=ap.parse_args()
w=a.out
w.mkdir()
for sub in ['src','olean','cases','logs','seeds']:
    (w/sub).mkdir()
prod=a.production
assert subprocess.check_output(['git','-C',prod,'rev-parse','HEAD'],text=True).strip().startswith('9796eb3d')
s=a.sdk
p=prod/'lean'
d=a.shared_stage
exe=p/'.lake/build/bin/patchelf'
sha=lambda file:hashlib.sha256(file.read_bytes()).hexdigest()
assert sha(exe)=='28cb0ca5fd6a68f67b38cd331443615b4d7b774a1bdf6afa513061404d9a5fb4'
env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[w/'olean',d/'olean',p/'.lake/packages/Cli/.lake/build/lib/lean'])),PATH=str(s/'bin')+os.pathsep+os.environ['PATH'])
for f in (packet/'source').glob('*.lean'):
    shutil.copyfile(f,w/'src'/f.name)
mods=json.loads((packet/'order.json').read_text())
for m in mods:
    with (w/'logs'/(m+'.log')).open('w') as log:
        subprocess.run([s/'bin/lean','-j1','-DwarningAsError=true','-DmaxHeartbeats=200000','-o',w/'olean'/(m+'.olean'),m+'.lean'],cwd=w/'src',env=env,check=True,stdout=log,stderr=subprocess.STDOUT)
with (w/'logs/kernel.log').open('w') as log:
    subprocess.run([s/'bin/leanchecker','--verbose',*mods],cwd=w/'src',env=env,check=True,stdout=log,stderr=subprocess.STDOUT)
ledger=w/'bindings.json.gz'
subprocess.run(['python3',packet/'inventory.py',w,d,prod,s,ledger],check=True,stdout=(w/'costs.json').open('w'))
assert json.loads(gzip.decompress(ledger.read_bytes()))==json.loads(gzip.decompress((packet/'evidence/bindings.json.gz').read_bytes()))
fixtures=json.loads((packet/'fixtures.json').read_text());original=a.apt.read_bytes()
assert hashlib.sha256(original).hexdigest()==fixtures['original']
for name,fixture in fixtures['cases'].items():
    b=bytearray(original)
    for offset,hexbytes in fixture['change']:
        patch=bytes.fromhex(hexbytes);b[offset:offset+len(patch)]=patch
    file=w/'seeds'/name;file.write_bytes(b)
    assert sha(file)==fixture['sha256']
manifest=json.loads((packet/'evidence/receipt.json').read_text())['cases']
paths=[k for k in manifest if k not in ('header-ident','index-conflict')]
resource.setrlimit(resource.RLIMIT_CORE,(0,0))

def run(argv):
 result=subprocess.run(list(map(str,argv)),env=env,cwd=w/'src',capture_output=True,text=True,timeout=90)
 return {'status':result.returncode,'stdout':result.stdout.strip(),'stderr':result.stderr.strip()}
def case(k):
 actual=w/'seeds'/k
 target=w/'cases'/k
 target.mkdir(exist_ok=True);src=target/'source';shutil.copyfile(actual,src);src.chmod(0o755)
 mid=target/'middle';end=target/'removed';again=target/'again';mid.write_bytes(b'untouched-destination')
 hsrc,hs=sha(src),sha(mid)
 record=dict(source=hsrc,sentinel=hs,request='libc.so.6')
 lean=lambda m,*args: run([s/'bin/lean','--run',w/'src'/(m+'.lean'),*args])
 def put(tag,cmd): record[tag]=run(cmd);return record[tag]['status']
 def call(tag,m,*args):record[tag]=lean(m,*args);return record[tag]['status']
 call('sourceWitness','OriginalWitness',src,'libc.so.6')
 call('recordWitness','RoleWitness',src,'libc.so.6')
 if k in paths:call('gate','FlagGates',src)
 if k.startswith('growth-'):call('capacity','SectionCapacity',src)
 put('kernelOriginal',[src,'--version'])
 success=put('normal',[exe,'--set-rpath','libc.so.6','--output',mid,src])==0
 record['after']=sha(mid)
 if record['sourceWitness']['status']==0:
    pm,pf,pr=(target/x for x in ['pure-middle','pure-removed','pure-repeated'])
    assert call('pure','PurePathSequence',src,pm,pf,pr)==0
    assert call('pureNames','ReopenPath',src,pm,pf)==0
    record.update(pureMiddle=sha(pm),pureRemoved=sha(pf),pureRepeated=sha(pr))
 if success:
    record['modeBeforeKernel']=oct(mid.stat().st_mode&0o777)
    mid.chmod(0o755)
    put('kernelTarget',[mid,'--version'])
    assert put('remove',[exe,'--remove-rpath','--output',end,mid])==0
    assert put('again',[exe,'--remove-rpath','--output',again,end])==0
    for label,file in [('kernelRemoved',end),('kernelRepeated',again)]:
        file.chmod(0o755);put(label,[file,'--version'])
    assert call('reopen','ReopenPath',src,mid,end)==0
    assert sha(end)==sha(again)==record['pureRemoved'] and sha(mid)==record['pureMiddle']
    record.update(removed=sha(end),repeated=sha(again))
 else:assert sha(mid)==hs
 assert sha(src)==hsrc==sha(actual)
 if k in paths:
    trusted=manifest[k]
    for key in trusted:
      if key!='modeBeforeKernel': assert record[key]==trusted[key],(k,key,record[key],trusted[key])
 else:
    assert record['sourceWitness']['status']==int(k=='index-conflict')
    assert success==(k=='header-ident')
 (target/'receipt.json').write_text(json.dumps(record,indent=2)+'\n')
 assert all(record[key]==val for key,val in manifest[k].items() if key!='modeBeforeKernel'),k
 return k,record
with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
 records=dict(pool.map(case,[*paths,'header-ident','index-conflict']))
(w/'receipt.json').write_text(json.dumps(dict(production='9796eb3d',binary=sha(exe),cases=records),indent=2)+'\n')

subprocess.run(['python3',packet/'provider.py','--case',w/'cases/baseline','--provider',a.provider,'--out',w/'providers'],check=True)
assert json.loads((w/'providers/choices.json').read_text())==json.loads((packet/'evidence/choices.json').read_text())
