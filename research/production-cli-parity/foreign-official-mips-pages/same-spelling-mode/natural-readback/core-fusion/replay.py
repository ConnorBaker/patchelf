"""Recheck the three proof substitutions against the same f400 production cone."""
import argparse, gzip, hashlib, json, os, subprocess, tempfile
from pathlib import Path

a = argparse.ArgumentParser()
a.add_argument('sdk',type=Path)
a.add_argument('library',type=Path)
a.add_argument('registry',type=Path)
o=a.parse_args()
sdk,lib,reg=map(Path.resolve,(o.sdk,o.library,o.registry))
here=Path(__file__).resolve().parent
repo=Path(subprocess.check_output(['git','-C',here,'rev-parse','--show-toplevel'],text=True).strip())
def h(b):
    return hashlib.sha256(b).hexdigest()
def blob(rev,path):
    return subprocess.check_output(['git','-C',repo,'show',rev+':'+str(path)])
counts=json.loads((here/'counts.json').read_text())
assert h(reg.read_bytes())==counts['product']['registry']
records=json.loads(gzip.decompress(reg.read_bytes()))
total=0
for name,r in records.items():
    path=Path(*name.split('.')).with_suffix('.lean')
    source=blob('f400bea0a4eff246562695bfc26b4ea419da0b17',Path('lean')/path)
    assert h(source)==r['source'],name
    for ext,digest in r['facets'].items():
        assert h((lib/path.with_suffix(ext)).read_bytes())==digest,(name,ext)
    total+=len(source.decode().splitlines())
assert (len(records),total)==(counts['product']['modules'],counts['product']['physical'])
with tempfile.TemporaryDirectory() as tmp:
    for kind in ('baseline','selective','candidate'):
        d=Path(tmp)/kind
        d.mkdir()
        env=dict(os.environ,PATH=str(sdk/'bin')+':'+os.environ['PATH'],LEAN_PATH=str(d)+':'+str(lib))
        def run(*cmd,**kwargs):
            return subprocess.run(cmd,cwd=d,env=env,check=True,**kwargs)
        names=('TagLaw','SharedAction')
        for name in names:
            path=(here.parent/(name+'.lean')).relative_to(repo)
            (d/path.name).write_bytes(blob('8bafa5d0dc2db28b157723b2b9909ed0789745f7',path))
        for patch in {'baseline':[],'selective':['core.patch'],'candidate':['core.patch','enumerated.patch']}[kind]:
            run('patch','-p0','-i',here/patch)
        for name,key in zip(names,('tag','shared')):
            src=d/(name+'.lean')
            assert h(src.read_bytes())==counts[kind][name]
            run('lean','-DwarningAsError=true','-o',name+'.olean',src.name)
            art=(d/(name+'.olean')).read_bytes()
            assert h(art)==counts[kind][key+'_olean'] and len(art)==counts[kind][key+'_bytes']
        run('leanchecker','SharedAction')
        assert run('lean','--run',here/'Controls.lean',capture_output=True,text=True).stdout==(here/'cases.txt').read_text()
        trace='import SharedAction\nopen Patchelf.Elf.ClassView.ModeSource\n#print axioms read_setPathRefs\nopen Lean in\nrun_cmd do\n  for n in (← getEnv).header.moduleNames do IO.println n\n'
        assert h(run('lean','--stdin',input=trace.encode(),capture_output=True).stdout)==counts[kind]['env']
print('Three public kernels and all fourteen paired-mode controls passed.')
