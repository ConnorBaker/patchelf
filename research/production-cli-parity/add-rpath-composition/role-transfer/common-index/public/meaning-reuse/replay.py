"""Rebuild the two changed production modules, compare the old/new bodies, and run the complete stored receipt."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess as sp
import sys
import tempfile

HERE = Path(__file__).resolve().parent
BASE = HERE.parent / 'original-roles'
PRODUCT = 'b606a959db75f4c44739d6dd11e731a17c3d1bbc'
ROSTER = json.loads(gzip.decompress((HERE.parent/'bindings.json.gz').read_bytes()))['roster']
REFERENCE = json.loads((BASE/'verified.json').read_text())
FILES = runpy.run_path(str(BASE/'replay.py'))
def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def compare(sdk, flat, t):
    repo = Path(sp.check_output(['git','-C',HERE,'rev-parse','--show-toplevel'],text=True).strip())
    def frozen(path):
        return sp.check_output(['git','-C',repo,'show',PRODUCT+':'+path])
    def link(src,dest):
        try: os.link(Path(src).resolve(),dest)
        except OSError: shutil.copyfile(src,dest)
    names = FILES['closure'](ROSTER,['Patchelf.CLI.Flags'])
    assert len(names)==145
    for n in names:
        p=flat/n.replace('.','/'); r=ROSTER[n]
        for ext,h in {'.lean':r['source'],**r['facets']}.items():
            assert sha(p.with_suffix(ext))==h,(n,ext)
    product=t/'product'; prod=product/'lean'; up=t/'proof'; law=t/'law'
    for d in [prod,up,law]: d.mkdir(parents=True)
    flags=prod/'Patchelf/CLI/Flags.lean'
    # Materialize the complete Lean namespace. Link only immutable prerequisites.
    for n in names-{'Patchelf.CLI.Flags'}:
        rel=Path(n.replace('.','/')); (prod/rel).parent.mkdir(parents=True,exist_ok=True)
        for ext in ['.lean',*ROSTER[n]['facets']]:
            link((flat/rel).with_suffix(ext),(prod/rel).with_suffix(ext))
    (product/'version').write_bytes(frozen('version'))
    flags.write_bytes(frozen('lean/Patchelf/CLI/Flags.lean'))
    (prod/'Patchelf/Main.lean').write_bytes(frozen('lean/Patchelf/Main.lean'))
    def apply(root,patch):
        sp.run(['patch','--batch','--forward','-p1','-i',str(HERE/patch)],cwd=root,check=True,stdout=sp.DEVNULL)
    apply(prod,'product.patch')
    def env(paths):
        result=os.environ|{'PATH':str(sdk)+':'+os.environ['PATH'],'LEAN_PATH':':'.join(map(str,paths))}
        for key in ['LD_LIBRARY_PATH','LD_PRELOAD','PATCHELF_DEBUG']: result.pop(key,None)
        return result
    def lean(root,paths,*args):
        sp.run([sdk/'lean','-DwarningAsError=true','-DmaxHeartbeats=200000',*args],cwd=root,env=env(paths),check=True,stdout=sys.stderr)
    def compile(root,paths,n):
        lean(root,paths,'-o',n+'.olean',n+'.lean')
    def kernel(root,paths,n):
        sp.run([sdk/'leanchecker',n],cwd=root,env=env(paths),check=True)
    def audit(root,paths,entry,modules):
        file=root/'Audit.lean'
        file.write_text('import '+entry+'\nimport Lean\nopen Lean Elab Command\nrun_elab do\n'
                        '  let e ← getEnv\n  for (n,_) in e.constants.toList do\n'
                        '    let some i := e.getModuleIdxFor? n | continue\n'
                        '    if ['+','.join('`'+n for n in modules)+'].contains e.header.moduleNames[i]! then\n'
                        '      let a ← Lean.collectAxioms n\n'
                        '      unless a.all ([``propext,``Quot.sound,``Classical.choice].contains ·) do throwError m!"{n} {a}"\n')
        lean(root,paths,'Audit.lean')
    for n in ['Patchelf/CLI/Flags','Patchelf/Main']: compile(prod,[prod,flat],n)
    kernel(prod,[prod,flat],'Patchelf.Main')
    text=flags.read_text()
    body=text[text.index('def storedRoleAppend'):text.index('\ndef flagFile (a : FlagArgs)',text.index('def storedRoleAppend'))]
    (law/'Candidate.lean').write_text('import Patchelf.CLI.Flags\nopen Patchelf Elf CLI ClassView MappedPathSet\nnamespace Candidate\n'+body+'\nend Candidate\n')
    for n in ['Law','Cases']: shutil.copyfile(HERE/(n+'.lean'),law/(n+'.lean'))
    for n in ['Candidate','Law','Cases']: compile(law,[law,flat],n)
    kernel(law,[law,flat],'Law')
    audit(law,[law,flat],'Cases',['Candidate','Law','Cases'])
    lower=runpy.run_path(str(FILES['SHARED']/'replay.py'))['lower']()
    modules=FILES['BASE']+FILES['NEW']
    for n in modules:
        path=up/(n+'.lean')
        path.write_bytes(lower[n] if n in FILES['BASE'] else (BASE/path.name).read_bytes())
        assert sha(path)==REFERENCE['modules'][n]['source'],n
    apply(up,'source.patch')
    paths=[up,prod,flat]
    for n in modules:compile(up,paths,n)
    for n in ['StoredSource','SourceCases']:kernel(up,paths,n)
    for n in ['Actual','SourceCases','Inspect','Run']:audit(up,paths,n,modules)
    ds=t/'cases';runpy.run_path(str(HERE.parents[1]/'replay.py'))['generate'](ds)
    for i in [0,1]:
        (ds/f'alias{i}').write_bytes(runpy.run_path(str(BASE/'alias.py'))['build']((ds/'aligned').read_bytes(),i))
    def exec_run(cwd,paths,*args):
        p=sp.run([sdk/'lean','--run',*map(str,args)],env=env(paths),cwd=cwd,capture_output=True,text=True)
        return [p.returncode,p.stdout.strip().splitlines(),p.stderr.strip().splitlines()]
    checks={}
    for name,old in REFERENCE['cases'].items():
        src=ds/name;out=t/(name+'.out');assert sha(src)==old['source']
        for key,driver in [('role-readings','SourceCases.lean'),('qualification','Actual.lean')]:
            got=exec_run(up,paths,driver,src,out)
            assert got==old[key],(name,key,got)
            if key=='qualification' and old['certified']: assert sha(out)==old['certified']
        raw=t/(name+'.raw')
        got=exec_run(up,paths,'Inspect.lean',src,raw)
        assert got==old['lower'] and (sha(raw) if raw.exists() else None)==old['raw'],(name,got)
        out.write_bytes(b'sentinel')
        got=exec_run(up,paths,'Run.lean','--add-rpath','x','--output',out,src)
        assert got==old['command'] and sha(out)==old['published'],(name,got)
        extra=exec_run(law,[law,flat],'Cases.lean',src,t/(name+'.paired'))
        assert extra[0]==0 and extra[2]==[],(name,extra)
        checks[name]={'source':old['source'],'outputOrSentinel':sha(out),'observations':extra[1]}
    proof=REFERENCE['modules']
    delta={n:len((up/(n+'.lean')).read_bytes().splitlines())-proof[n]['physical'] for n in modules}
    plines=len(flags.read_bytes().splitlines())-ROSTER['Patchelf.CLI.Flags']['physical']
    assert all([plines==2,sum(delta.values())==9]),(plines,delta)
    roots={'Main':34677+plines,'receipt':35286+plines+sum(delta[n] for n in ['Source','StoredSource','Original']),
           'MainProofAndControls':35416+plines+sum(delta.values())}
    return {'product':PRODUCT,'sourceCostDelta':delta,'productLineDelta':plines,'physical':roots,'cases':checks,
            'compiled':{n:sha(f) for n,f in [('Flags',flags.with_suffix('.olean')),('Main',prod/'Patchelf/Main.olean'),
                        ('Law',law/'Law.olean'),('StoredSource',up/'StoredSource.olean')]}}

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('sdk',type=Path);p.add_argument('flat',type=Path)
    a=p.parse_args()
    with tempfile.TemporaryDirectory(prefix='ordinary-add-meaning-') as tmp:
        print(json.dumps(compare(a.sdk.resolve(),a.flat.resolve(),Path(tmp)),indent=2))
