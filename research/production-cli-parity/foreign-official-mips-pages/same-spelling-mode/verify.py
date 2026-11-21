"""Replay the proof on a coherent product library built at revision 799efe3a."""
import argparse,hashlib,gzip,json,os,shutil,subprocess,tempfile
from pathlib import Path
p=argparse.ArgumentParser(description=__doc__)
for name in ['sdk','project','library','cli']:p.add_argument('--'+name,required=True,type=Path)
p.add_argument('--exact-facets',action='store_true')
a=p.parse_args(); here=Path(__file__).resolve().parent
sdk=a.sdk.resolve()/'bin';lib=a.library.resolve()
cliLib=a.cli.resolve()/'.lake/build/lib/lean'
roots=[lib,cliLib]
with tempfile.TemporaryDirectory() as tmp:
    d=Path(tmp)
    env=dict(os.environ,PATH=str(sdk)+':'+os.environ['PATH'],LEAN_PATH=os.pathsep.join(map(str,[d]+roots)))
    def run(*c):return subprocess.check_output(c,cwd=d,env=env,text=True)
    roster=json.load(gzip.open(here/'bindings.json.gz'))
    for mod,e in roster.items():
        m=Path(*mod.split('.'));s=(a.cli if mod.startswith('Cli.') else a.project)/m.with_suffix('.lean')
        assert hashlib.sha256(s.read_bytes()).hexdigest()==e['source'],s
        imports={}
        for line in run(sdk/'lean','--deps',s.resolve()).splitlines():
            path=Path(line)
            for root in roots:
                if path.is_relative_to(root):
                    name='.'.join(path.relative_to(root).with_suffix('').parts)
                    imports[name]=hashlib.sha256(path.read_bytes()).hexdigest()
                    break
        assert imports.keys()==e['imports'].keys(),mod
        if a.exact_facets:
            assert imports==e['imports']
            for ext,key in [('.olean','olean'),('.ir','ir')]:
                art=next(x/m.with_suffix(ext) for x in roots if (x/m.with_suffix(ext)).exists())
                assert hashlib.sha256(art.read_bytes()).hexdigest()==e[key]
    for name in ['FitReadLaw','RemovalLaw','ModeLaw']:
        shutil.copy(here/(name+'.lean'),d)
        run(sdk/'lean','-DwarningAsError=true','-o',name+'.olean',name+'.lean')
        run(sdk/'leanchecker',name)
    shutil.copy(here/'Audit.lean',d)
    assert run(sdk/'lean','Audit.lean')==(here/'audit.log').read_text()
print(len(roster),'source modules and direct import graphs verified; three research kernels passed')
