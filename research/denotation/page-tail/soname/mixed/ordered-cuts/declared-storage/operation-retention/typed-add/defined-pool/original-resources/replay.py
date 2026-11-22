"""Replay the two proofs at the same public staging equation, then the ELF controls."""
from pathlib import Path
import argparse, gzip, hashlib, json, os, shutil, struct, subprocess, tarfile, tempfile

HERE=Path(__file__).resolve().parent
ORDER='DefinedRoles Tags Entry Occurrence MovedNames TypedNames Selected Proposal Wire Source VersionExit'.split()
def sha(b):return hashlib.sha256(b).hexdigest()
def load(p):return json.loads(gzip.decompress(p.read_bytes()))
def run(argv,loc,env,expect=0):
    p=subprocess.run(argv,cwd=loc,env=env,capture_output=True,text=True)
    if p.returncode!=expect:raise ValueError((argv,p.returncode,p.stdout,p.stderr))
    return (p.stdout+p.stderr).strip()
def verify(sdk,lib,repo):
    base=load(HERE/'inputs.json.gz')
    assert sha((sdk/'lean').read_bytes())==base['sdk']
    assert sha((HERE.parent/'bindings.json.gz').read_bytes())==base['affected']
    cli=repo/'lean/.lake/packages/Cli'
    for n,m in base['modules'].items():
        name=n.replace('.','/')
        external=n.startswith('Cli.')
        root,tree,path=(cli,base['Cli'],name) if external else (repo,base['source'],'lean/'+name)
        blob=subprocess.check_output(['git','-C',root,'show',tree+':'+path+'.lean'])
        assert sha(blob)==m['source'] and len(blob.splitlines())==m['physical'],n
        for ext,h in m['facets'].items():
            assert sha((lib/(name+ext)).read_bytes())==h,(n,ext)
    return base['modules']
def proof(work,sdk,lib,repo,normal,compare):
    work.mkdir()
    env=os.environ|{'LEAN_PATH':str(work)+':'+str(lib),'PATH':str(sdk)+':'+os.environ['PATH']}
    order=ORDER.copy()
    for n in order:shutil.copyfile(HERE/(n+'.lean'),work/(n+'.lean'))
    if compare:
        folder=repo/'research/production-cli-parity/verdef-cleanup'
        shutil.copyfile(folder/'VerdefNames.lean',work/'VerdefNames.lean')
        run(['git','apply','--include=VerdefNames.lean',folder/'ordered-occurrences/proof.patch'],work,env)
        shutil.copyfile(HERE/'Occurrence-compat.lean',work/'Occurrence.lean')
        order.insert(order.index('Occurrence'),'VerdefNames')
    graph={}
    for n in order:
        f=work/(n+'.lean')
        deps=run([sdk/'lean','--deps',f.name],work,env).splitlines()
        direct=[]
        for path in map(Path,deps):
            for prefix in (work,lib):
                if path.is_relative_to(prefix):
                    direct.append('.'.join(path.relative_to(prefix).with_suffix('').parts));break
        run([sdk/'lean','--root=.','-DwarningAsError=true','-DmaxHeartbeats=200000','-o',n+'.olean',f.name],work,env)
        b=f.read_bytes()
        graph[n]=dict(source=sha(b),olean=sha(f.with_suffix('.olean').read_bytes()),
                      physical=len(b.splitlines()),nonblank=sum(bool(x.strip()) for x in b.splitlines()),direct=sorted(direct))
    run([sdk/'leanchecker','VersionExit','Source'],work,env)
    axioms=run([sdk/'lean','-DwarningAsError=true',HERE/'Audit.lean'],work,env)
    merged=normal|graph
    def cost(roots):
        found=set()
        while roots:
            for n in roots:
                assert n in merged,n
                found.add(n)
            roots={i for n in roots for i in merged[n]['direct']} - found
        return dict(modules=len(found),physical=sum(merged[n]['physical'] for n in found),
                    nonblank=sum(merged[n]['nonblank'] for n in found),edges=sum(len(merged[n]['direct']) for n in found))
    return dict(graph=graph,checked=['VersionExit','Source'],axioms=axioms,cost={n:cost({n}) for n in ('Source','VersionExit','Entry')},
                withMain=cost({'VersionExit','Patchelf.Main'})),env
def control(work,sdk,lib,repo,env):
    cases=work.parent/'cases';cases.mkdir()
    saved=load(HERE.parent/'results.json.gz')['exactFiles']
    with tarfile.open(HERE.parent/'subjects.tar.xz') as a:
        for m in a:
            idx,tag=m.name.split('/')
            assert idx in ('12','36','37','40') and tag in ('src','upstream','selected','candidate')
            p=cases/idx/tag;p.parent.mkdir(exist_ok=True)
            b=a.extractfile(m).read()
            assert sha(b)==saved[m.name];p.write_bytes(b)
    (work/'Public.lean').write_text('import Patchelf.Main\n')
    for n in ('Attempt','Observe'):
        shutil.copyfile(HERE/(n+'.lean'),work/(n+'.lean'))
        run([sdk/'lean','-DwarningAsError=true','-DmaxHeartbeats=200000',n+'.lean'],work,env)
    ffi=bytearray((cases/'36/src').read_bytes())
    ph=struct.unpack_from('<Q',ffi,32)[0];pn=struct.unpack_from('<H',ffi,56)[0]
    programs=[(ph+56*i,struct.unpack_from('<I',ffi,ph+56*i)[0]) for i in range(pn)]
    dyn=struct.unpack_from('<Q',ffi,next(off for off,kind in programs if kind==2)+8)[0]
    def row(tag):return next(j for j in range(dyn,dyn+4096,16) if struct.unpack_from('<Q',ffi,j)[0]==tag)
    value=row(5)+8
    stack=next(off for off,kind in programs if kind==0x6474e551)
    watched=ffi.copy();struct.pack_into('<IIQQQQQQ',watched,stack,0x60000040,4,value,value,value,8,8,1)
    (cases/'36/os0').write_bytes(watched)
    unknown=ffi.copy();struct.pack_into('<QQ',unknown,row(24),0x6ffffdfd,0);(cases/'36/posflag').write_bytes(unknown)
    first=run([sdk/'lean','--run','Observe.lean',*[f'../cases/{i}' for i in ('12','36','37','40')]],work,env)
    trial=run([sdk/'lean','--run','Attempt.lean','../cases/36/src','../cases/36/os0','../cases/36/posflag'],work,env)
    results={}
    for stem in ('12/src','36/src','37/src','40/src','36/os0','36/posflag'):
        src=cases/stem;out=src.with_suffix('.destination');out.write_bytes(b'sentinel')
        failure=src.name!='src'
        stderr=run([sdk/'lean','--run','Public.lean','--force-rpath','--set-rpath','$ORIGIN/../lib',
                    '--output',str(out),str(src)],work,env,expect=1 if failure else 0)
        assert (out.read_bytes()==b'sentinel') if failure else sha(out.read_bytes())==saved[stem.replace('/src','/candidate')]
        results[stem]=dict(source=sha(src.read_bytes()),exit=int(failure),destination=sha(out.read_bytes()),message=stderr)
    return dict(positive=first,discriminators=trial,public=results)
def main():
    a=argparse.ArgumentParser(description=__doc__);a.add_argument('sdk',type=Path);a.add_argument('flat',type=Path)
    a.add_argument('--save',type=Path);x=a.parse_args()
    sdk=x.sdk.resolve();lib=x.flat.resolve();repo=Path(subprocess.check_output(['git','-C',HERE,'rev-parse','--show-toplevel'],text=True).strip())
    normal=verify(sdk,lib,repo)
    with tempfile.TemporaryDirectory(prefix='patchelf-definitions-replay-') as temp:
        d=Path(temp)
        current,env=proof(d/'direct',sdk,lib,repo,normal,False)
        historical,_=proof(d/'reuse',sdk,lib,repo,normal,True)
        cases=control(d/'direct',sdk,lib,repo,env)
        answer=dict(direct=current,reuse=historical,controls=cases)
    if x.save:
        x.save.write_bytes(gzip.compress(json.dumps(answer,sort_keys=True,indent=2).encode(),mtime=0))
    else:assert answer==load(HERE/'verified.json.gz')
    print(json.dumps({k:[v['withMain'],v['axioms']] for k,v in answer.items() if 'withMain' in v},indent=2))
if __name__=='__main__':main()
