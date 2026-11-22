"""Rebind the sole changed caller cone on selected 92d3438f4 against the verified VM."""
from pathlib import Path
import argparse,gzip,hashlib,json,os,subprocess

HERE=Path(__file__).resolve().parent
RESEARCH=next(p for p in HERE.parents if p.name=='research')
SELECTED='92d3438f49baacc790ba956b413263961a70aa20'
MAPPED='Patchelf.Elf.MappedPathSet'
def sha(data):return hashlib.sha256(data).hexdigest()
def file_sha(path):return sha(path.read_bytes())
def packed(path):return json.loads(gzip.decompress(path.read_bytes()))
def git(repo,rev,file):return subprocess.check_output(['git','-C',repo,'show',rev+':'+file])
def rebind(work,donor,sdk):
    repo=RESEARCH.parent;cli=repo/'lean/.lake/packages/Cli'
    normal=packed(RESEARCH/'denotation/page-tail/soname/mixed/ordered-cuts/normal-native-92d3438f4/main.json.gz')
    native=normal['modules'];bootstrap=packed(HERE.parents[3]/'bindings.json.gz')
    original=bootstrap['modules'];prior=json.loads((donor/'built.json').read_text())
    baseManifest=HERE.parents[1]/'ordinary-source/parent-vm.json.gz'
    recorded=(packed(baseManifest) if baseManifest.exists() else
              json.loads(gzip.decompress(git(repo,'ad3fa3ba2',str(baseManifest.relative_to(repo))))))
    assert prior==recorded and prior['source']==bootstrap['source']
    assert normal['sdk']['lean']==bootstrap['sdk']==file_sha(sdk/'lean')
    assert normal['Cli']==bootstrap['Cli']
    assert not subprocess.check_output(['git','-C',repo,'diff',SELECTED,'03b09da90','--','lean/Patchelf'])
    work.mkdir(exist_ok=False);lib=work/'lib';src=work/'src'
    (work/'version').write_bytes(git(repo,SELECTED,'version'))
    affected={n for n,r in native.items() if n not in original or original[n]['source']!=r['sourceSHA']
              or set(original[n]['direct'])!=set(r['direct'])}
    changed=sorted(affected);affected.add(MAPPED)
    while (updated:=affected|{n for n,r in native.items() if set(r['direct']) & affected})!=affected:
        affected=updated
    assert MAPPED in affected and 'Patchelf.Main' in affected
    schema=json.loads((HERE.parent/'selected.json').read_text())
    for n,r in native.items():
        prefix=n.replace('.','/');rel=prefix+'.lean'
        old=original[n]
        assert file_sha(donor/'src'/rel)==old['source']
        for ext,h in prior['facets'][n].items():assert file_sha(donor/'lib'/(prefix+ext))==h
        raw=git(cli,normal['Cli'],rel) if n.startswith('Cli.') else git(repo,SELECTED,'lean/'+rel)
        assert sha(raw)==r['sourceSHA'] and len(raw.splitlines())==r['physical']
        f=src/rel;f.parent.mkdir(parents=True,exist_ok=True);f.write_bytes(raw)
        if n not in affected:
            for ext in r['facets']:
                obj=lib/(prefix+ext);obj.parent.mkdir(parents=True,exist_ok=True)
                os.link(donor/'lib'/(prefix+ext),obj)
    patch=HERE.parent/'exact.patch'
    assert file_sha(patch)==schema['patch']
    subprocess.run(['patch','--batch','--fuzz=0','-p2','-i',patch],cwd=src,check=True)
    assert file_sha(src/(MAPPED.replace('.','/')+'.lean'))==schema['patched']
    env=os.environ|{'PATH':str(sdk)+':'+os.environ['PATH'],'LEAN_PATH':str(lib)}
    rest=set(native);done={};edges=0;physical=0;nonblank=0
    while rest:
        ready=sorted(n for n in rest if set(native[n]['direct'])<=done.keys());assert ready
        for n in ready:
            prefix=n.replace('.','/');text=(src/(prefix+'.lean')).read_bytes()
            obj=lib/(prefix+'.olean');obj.parent.mkdir(parents=True,exist_ok=True)
            if n in affected:
                subprocess.run([sdk/'lean','-DwarningAsError=true','-DmaxHeartbeats=200000','-o',obj,prefix+'.lean'],env=env,cwd=src,check=True)
            deps=subprocess.check_output([sdk/'lean','--deps',prefix+'.lean'],env=env,cwd=src,text=True).splitlines()
            actual=sorted('.'.join(p.relative_to(lib).with_suffix('').parts) for p in map(Path,deps) if p.is_relative_to(lib))
            actual=sorted(set(actual))
            assert actual==sorted(native[n]['direct']),n
            line_count=len(text.splitlines());nonempty=sum(bool(line.strip()) for line in text.splitlines())
            edges+=len(actual);physical+=line_count;nonblank+=nonempty
            done[n]=dict(source=sha(text),direct=actual,facets={e:file_sha(lib/(prefix+e)) for e in native[n]['facets']},
                         physical=line_count,nonblank=nonempty)
            rest.remove(n)
    roots=['Patchelf.Main',MAPPED]
    subprocess.run([sdk/'leanchecker',*roots],env=env,cwd=src,check=True)
    axioms=b'import Patchelf.Main\n#print axioms Patchelf.Elf.ClassView.MappedPathSet.versionSlotFrom\n'
    out=subprocess.check_output([sdk/'lean','--stdin'],env=env,cwd=src,input=axioms).decode().strip()
    assert out==schema['axioms']
    law=work/'law';law.mkdir()
    lawSource=(HERE.parent/'Overlap.lean').read_bytes();(law/'Overlap.lean').write_bytes(lawSource)
    le={**env,'LEAN_PATH':str(law)+':'+str(lib)}
    outLaw=subprocess.check_output([sdk/'lean','-DwarningAsError=true','-DmaxHeartbeats=200000','-o','Overlap.olean','Overlap.lean'],env=le,cwd=law,text=True).strip()
    subprocess.run([sdk/'leanchecker','Overlap'],env=le,cwd=law,check=True)
    receipt=dict(selected=SELECTED,changesFromDonor=changed,recompiled=sorted(affected),modules=done,
                 roots=roots,axioms=out,cost=dict(modules=len(done),physical=physical,nonblank=nonblank,edges=edges))
    receipt['positional']=dict(source=sha(lawSource),physical=len(lawSource.splitlines()),axioms=outLaw)
    (work/'bound.json.gz').write_bytes(gzip.compress(json.dumps(receipt,sort_keys=True).encode(),mtime=0))
if __name__=='__main__':
    a=argparse.ArgumentParser(description=__doc__)
    for k in ['work','donor','sdk']:a.add_argument(k,type=Path)
    x=a.parse_args();rebind(x.work.resolve(),x.donor.resolve(),x.sdk.resolve())
