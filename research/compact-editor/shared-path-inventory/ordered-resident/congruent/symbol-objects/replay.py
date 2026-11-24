"""Check the registered proof and package consumers on the pinned GNU AArch64 toolchain."""
import hashlib
import io
import json
import os
from pathlib import Path
import shutil
import subprocess as sp
import sys
import tarfile
from tempfile import TemporaryDirectory

packet=Path(__file__).resolve().parent
sys.path.insert(0,str(packet.parents[1]))
import packages

repo=Path(sp.check_output(['git','-C',packet,'rev-parse','--show-toplevel'],text=True).strip())
def run(*args,cwd=None,env=None):
    return sp.run(args,cwd=cwd,env=env,check=True,text=True)

def output(*args,cwd=None,env=None):
    return sp.check_output(args,cwd=cwd,env=env,text=True)

def sources(w):
    arch=sp.check_output(['git','-C',repo,'archive','5738d9a6cb3bf873fc59cf5767314215174d5d77','editor'])
    with tarfile.open(fileobj=io.BytesIO(arch)) as member:
        member.extractall(w,filter='data')
    shutil.copyfile(w/'editor/proofs/WheelDirectory.lean',w/'prior.lean')
    for patch in [packet.parents[1]/'combined.patch',packet.parent/'compact.patch',packet/'register.patch']:
        run('git','apply','--no-index',patch,cwd=w)
    for name in ['Subscriptions.lean','Resources.lean']:
        shutil.copy2(packet/name,w/'editor/proofs'/name)
    run('lake','build','patchelf',cwd=w/'editor')
    run('./proofs/check',cwd=w/'editor')
    run(sys.executable,'-B',packet/'compat.py',w/'prior.lean',w/'editor/proofs/WheelDirectory.lean',w/'Compare.lean')
    run('lake','env','lean','-DwarningAsError=true','-R',w,'-o',w/'Compare.olean',w/'Compare.lean',cwd=w/'editor/proofs')

def cases(w):
    proof=w/'editor/proofs'
    binary=w/'editor/.lake/build/bin/patchelf'
    assert hashlib.sha256(binary.read_bytes()).hexdigest()=='4cc9244060b9edf0dd0628cbaffcacb0292a6c8a321766c83bd98383bf9d793c'
    src=packages.build(w,'fixed')
    d=src.parent; journal=w/'journal';journal.mkdir()
    run(sys.executable,'-B',packet/'journal.py',w/'editor/Editor/Dynamic.lean',w/'Journal.lean')
    run('lake','env','lean','--run',w/'Journal.lean',src,journal,cwd=proof)
    detached=d/'detached.so';new=d/'detached-replace.so';active=d/'active.so'
    def roster(mode,a,b):
        return output('lake','env','lean','--run',packet.parent/'Detached.lean',mode,a,b,cwd=proof).strip()
    assert 'entries 6 -> 0; Except.error' in roster('move',src,detached)
    args=['--replace-needed',packages.old,packages.new,'--output']
    run(binary,*args,new,detached);run(binary,*args,active,src)
    rt=output(sys.executable,'-B',packet/'package-control.py',d,packet.parent/'link-map.py')
    loader=[]
    for s in rt.splitlines():
        a=json.loads(s);a['file']=Path(a['file']).name;loader.append(a)
    checks=json.loads((packet/'receipt.json').read_text())['checks']
    def match(name,text):assert hashlib.sha256(text.encode()).hexdigest()==checks[name],name
    match('process',json.dumps(loader,sort_keys=True))
    expected={'detached-replace':'entries 6 -> 0; Except.error','active':'entries 6 -> 6; Except.ok',
              'retarget':'entries 6 -> 6; Except.error'}
    for n,check in expected.items():assert check in roster('compare',src,d/(n+'.so'))
    assert 'entries 6 -> 6; Except.ok' in roster('compare',d/'zero1.so',d/'zero2.so')
    paths=output('lake','env','printenv','LEAN_PATH',cwd=proof).strip()+os.pathsep+str(w)
    env=dict(os.environ,LEAN_PATH=paths)
    def probe(file,*args):
        return output('lean','-DwarningAsError=true','--run',packet/file,*args,cwd=proof,env=env).strip()
    def files(names):return [d/(n+'.so') for n in names.split()]
    labels='original detached detached-replace retarget resize active comment metadata stripped-debug stripped'
    keys=probe('Probe.lean',*files(labels))
    match('ordinals',keys)
    zeros=probe('Probe.lean',*files('zero1 zero2'))
    match('zeros',zeros)
    decision=probe('Schedule.lean',src,new,journal)
    match('schedules',decision)
    shutil.copyfile(packet/'IndexedObject.lean',w/'IndexedObject.lean')
    run('lean','-DwarningAsError=true','-o','IndexedObject.olean','IndexedObject.lean',cwd=w,env=env)
    named=probe('NamedProbe.lean',*files(labels+' zero1 zero2'))
    match('named',named)
    print(decision)

if __name__=='__main__':
    with TemporaryDirectory(prefix='patchelf-object-subscriptions.') as temp:
        root=Path(temp);sources(root);cases(root)
