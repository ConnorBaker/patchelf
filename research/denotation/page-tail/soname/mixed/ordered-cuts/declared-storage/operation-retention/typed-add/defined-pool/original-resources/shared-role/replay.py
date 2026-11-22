"""Re-elaborate the affected product, compare both source proofs, and run whole public commands.

Use the exact a98d flat prefix described in ../../combined-publication/bindings.json.
The replay uses one self-cleaning temporary directory.
"""
from pathlib import Path
import argparse,gzip,hashlib,json,os,shutil,subprocess,sys,tempfile
from prior import previous
HERE=Path(__file__).resolve().parent
ORDER='DefinedRoles Tags Entry Occurrence MovedNames TypedNames Selected Proposal Wire Source VersionExit'.split()
EXTRA=['PriorBodies','Acquisition','Materials','PriorClients','Clients']
def sha(b):return hashlib.sha256(b).hexdigest()
def gz(p):return json.loads(gzip.decompress(p.read_bytes()))
def audit(s,repo,sdk,base,build):
    initial=gz(HERE.parent/'inputs.json.gz')
    assert sha((sdk/'lean').read_bytes())==initial['sdk']
    baseline=json.loads((HERE.parents[1]/'combined-publication/bindings.json').read_bytes())
    assert sha((HERE.parent/'inputs.json.gz').read_bytes())==baseline['roster']
    normal=initial['modules']
    for n,rec in baseline['changed'].items():
        normal[n].update(source=rec['source'],direct=rec['imports'],facets=rec['facets'])
    for mod,rec in normal.items():
        path=mod.replace('.','/')+'.lean'
        ext=mod.startswith('Cli.')
        origin=repo/'lean/.lake/packages/Cli' if ext else repo
        revision=initial['Cli'] if ext else baseline['product']
        data=subprocess.check_output(['git','-C',origin,'show',revision+':'+('' if ext else 'lean/')+path])
        assert sha(data)==rec['source']
        rec.update(physical=len(data.splitlines()),nonblank=sum(bool(l.strip()) for l in data.splitlines()))
    report={}
    for leg,lib in [('old',base),('new',s/'lib')]:
        work=s/(leg+'Proof');work.mkdir(exist_ok=True)
        overlay={k:v.copy() for k,v in normal.items()}
        if leg=='new':
            for n,rec in gz(HERE/'bindings.json.gz')['bound'].items():
                data=(s/'src'/(n.replace('.','/')+'.lean')).read_bytes()
                overlay[n].update(rec,physical=len(data.splitlines()),nonblank=sum(bool(l.strip()) for l in data.splitlines()))
        env=os.environ|dict(LEAN_PATH=str(work)+':'+str(lib),PATH=str(sdk)+':'+os.environ['PATH'])
        def run(args):
            return subprocess.check_output(args,cwd=work,env=env,stderr=subprocess.STDOUT,text=True)
        modules=ORDER.copy();roots=['Source','VersionExit']
        if build:
            for n in ORDER:shutil.copyfile(HERE.parent/(n+'.lean'),work/(n+'.lean'))
            run(['git','apply',HERE/'mask-proof.patch'])
            if leg=='new':
                run(['git','apply',HERE/'source-proof.patch'])
                previous(repo,work)
                for n in ['Acquisition','Materials','Clients']:shutil.copyfile(HERE/(n+'.lean'),work/(n+'.lean'))
        if leg=='new':
            modules+=EXTRA;roots+=['Clients']
        for n in modules:
            file=work/(n+'.lean');data=file.read_bytes()
            deps=run([sdk/'lean','--deps',file.name]).splitlines()
            direct=sorted('.'.join(f.relative_to(prefix).with_suffix('').parts) for f in map(Path,deps)
                for prefix in [lib,work] if f.is_relative_to(prefix))
            if build:run([sdk/'lean','--root=.','-DwarningAsError=true','-DmaxHeartbeats=200000','-o',n+'.olean',file.name])
            overlay[n]=dict(source=sha(data),olean=sha((work/(n+'.olean')).read_bytes()),direct=direct,
                physical=len(data.splitlines()),nonblank=sum(bool(l.strip()) for l in data.splitlines()))
        run([sdk/'leanchecker',*roots])
        audit=(HERE.parent/'Audit.lean').read_text()
        if leg=='new':
            audit=audit.replace('import VersionExit','import VersionExit\nimport Clients')
            audit=audit.replace('unless moduleName ==', 'if name == `Patchelf.Elf.ClassView.DefinitionArea.checkRole || name == `Patchelf.CLI.definedPoolReads || name == `Patchelf.Elf.NeededReplacement.spellingMaterials || !(moduleName ==').replace("moduleName.toString.contains '.' do","moduleName.toString.contains '.') then")
        (work/'All.lean').write_text(audit)
        axioms=run([sdk/'lean','-DwarningAsError=true','-DmaxHeartbeats=200000','All.lean']).strip()
        def cost(roots):
            found=set()
            while roots:
                found.update(roots);roots={i for n in roots for i in overlay[n]['direct']}-found
            return [len(found),sum(overlay[n]['physical'] for n in found),sum(overlay[n]['nonblank'] for n in found),sum(len(overlay[n]['direct']) for n in found)]
        report[leg]=dict(roots={n:cost({n}) for n in ['Patchelf.Main',*roots]},
            supported=cost({'Patchelf.Main','VersionExit'}),withComparison=cost({'Patchelf.Main',*roots}),
            graph={n:overlay[n] for n in modules},axioms=axioms)
    return report
def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('sdk',type=Path);parser.add_argument('a98d',type=Path)
    a=parser.parse_args();sdk=a.sdk.resolve();base=a.a98d.resolve()
    repo=Path(subprocess.check_output(['git','-C',HERE,'rev-parse','--show-toplevel'],text=True).strip())
    with tempfile.TemporaryDirectory(prefix='patchelf-version-roles-') as t:
        s=Path(t)
        (s/'version').write_bytes(subprocess.check_output(['git','-C',repo,'show','a98d3657d:version']))
        subprocess.run([sys.executable,HERE/'product.py',s,base,sdk],cwd=repo,check=True)
        assert json.loads((s/'new.json').read_bytes())==gz(HERE/'bindings.json.gz')
        assert audit(s,repo,sdk,base,True)==gz(HERE/'proofs.json.gz')
        shutil.copyfile(HERE/'Cases.lean',s/'Cases.lean')
        for mode in ['old','new']:
            subprocess.run([sys.executable,HERE/'controls.py',s,mode,sdk,base],cwd=repo,check=True)
            assert json.loads((s/(mode+'-controls.json')).read_bytes())==gz(HERE/'controls.json.gz')
    print('Matched both command and acquisition comparisons, the original-resource proof, and all complete controls.')
if __name__=='__main__':main()
