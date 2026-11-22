"""Prove the 8d616f014 named/linked/mapped common word and replay its domain."""
from pathlib import Path
import argparse
import gzip
import hashlib
import json
import os
import runpy
import shutil
import subprocess as sp
import sys
import tarfile
import tempfile

HERE=Path(__file__).resolve().parent
OLD=HERE.parent
PRODUCT='8d616f014b1e0b209657e70499a433afed94cf9a'
RESEARCH=['IndexWindows','Original','Source','StoredSource','NamedCases']
def sha(b): return hashlib.sha256(b).hexdigest()

def run(sdk,lib,work):
    sys.dont_write_bytecode=True
    prior=runpy.run_path(str(OLD/'replay.py'))
    authority=OLD.parent/'named-site/bindings.json.gz'
    native=json.load(gzip.open(authority))
    assert native['product']==PRODUCT
    baseline=native['roster']
    product=prior['closure'](baseline,['Patchelf.Main'])
    # Source identity comes from the product commit, including both edited files.
    # Private Lean-Cli is unchanged, authenticated by the complete earlier receipt.
    for m in sorted(product):
        root=lib/m.replace('.','/')
        raw=root.with_suffix('.lean').read_bytes()
        expected=(sp.check_output(['git','show',PRODUCT+':lean/'+m.replace('.','/')+'.lean'],cwd=HERE)
                  if m.startswith('Patchelf.') else None)
        if expected is None:assert sha(raw)==baseline[m]['source'],m
        else:assert raw==expected,m
        direct=baseline[m]['direct']
        curr={'source':sha(raw),'physical':len(raw.splitlines()),'direct':direct,
              'facets':{ext:sha(root.with_suffix(ext).read_bytes()) for ext in baseline[m]['facets']}}
        assert all(curr[k]==baseline[m][k] for k in curr),m
    env=os.environ|{'PATH':str(sdk)+os.pathsep+os.environ['PATH'],'LEAN_PATH':os.pathsep.join(map(str,[work,lib]))}
    for k in ['LD_PRELOAD','LD_AUDIT','LD_LIBRARY_PATH','PATCHELF_DEBUG']:env.pop(k,None)
    def runlean(args,**kw):return sp.check_output([sdk/'lean',*args],cwd=work,env=env,text=True,**kw)
    def imports(file):
        paths=runlean(['--deps',str(file)]).splitlines()
        return sorted({'.'.join(Path(p).relative_to(q).with_suffix('').parts) for p in paths for q in (work,lib) if Path(p).is_relative_to(q)})
    # The frozen edits preserve the changed compilation units' actual import names.
    for m in ['Patchelf.CLI.Flags','Patchelf.Elf.MappedPathSet']:
        assert imports((lib/m.replace('.','/')).with_suffix('.lean'))==baseline[m]['direct'],m
    historical=runpy.run_path(str(prior['SHARED']/'replay.py'))['lower']()
    for m in prior['BASE']:(work/(m+'.lean')).write_bytes(historical[m])
    for m in RESEARCH:shutil.copy((HERE if m=='NamedCases' else OLD)/(m+'.lean'),work)
    sp.run(['git','apply','--no-index','--unsafe-paths',str(HERE/'changes.patch')],cwd=work,check=True)
    records={}
    for m in prior['BASE']+RESEARCH:
        file=work/(m+'.lean')
        runlean([*prior['FLAGS'],'-o',m+'.olean',file.name])
        records[m]={'source':sha(file.read_bytes()),'physical':len(file.read_bytes().splitlines()),'direct':imports(file),
                    'facets':{ext:sha(file.with_suffix(ext).read_bytes()) for ext in ['.olean','.olean.private','.olean.server','.ir'] if file.with_suffix(ext).is_file()}}
    sp.run([sdk/'leanchecker','--fresh','StoredSource'],cwd=work,env=env,check=True)
    from_names=','.join('`'+x for x in records)
    (work/'Audit.lean').write_text('import NamedCases\nimport Lean\nopen Lean Elab Command\nrun_elab do\n'
        '  let e ← getEnv\n  let mut c := 0\n  for (n,_) in e.constants.toList do\n'
        '    let some i := e.getModuleIdxFor? n | continue\n    if ['+from_names+'].contains e.header.moduleNames[i]! then\n'
        '      let ax ← Lean.collectAxioms n\n      unless ax.all ([``propext,``Quot.sound,``Classical.choice].contains ·) do throwError m!"{n} {ax}"\n'
        '      c := c+1\n  logInfo m!"std3 {c}"\n')
    audit=runlean([*prior['FLAGS'],'Audit.lean']).strip()
    named=OLD.parent/'named-site'
    b=work/'original';runpy.run_path(str(OLD.parent.parent/'replay.py'))['generate'](b)
    with tarfile.open(named/'normal-native-8d616f014/three-fixtures.tar.gz') as f:
        for n in ['source','third','out54']:(b/n).write_bytes(f.extractfile(n).read())
    alias=runpy.run_path(str(OLD/'alias.py'))['build']
    shadow=runpy.run_path(str(named/'cases.py'))['shadowed']
    for i in [0,1]:(b/f'alias{i}').write_bytes(alias((b/'aligned').read_bytes(),i))
    for n,split in [('partial',True),('full',False)]:(b/n).write_bytes(shadow((b/'source').read_bytes(),split))
    cases={}
    for n in ['source','aligned','missing','alias0','alias1','third','partial','full']:
        out=b/(n+'.proof')
        msg=runlean(['--run','NamedCases.lean',str(b/n),str(out)]).strip()
        cases[n]={'source':sha((b/n).read_bytes()),'status':msg,'out':sha(out.read_bytes()) if out.exists() else None}
    assert (b/'source.proof').read_bytes()==(b/'out54').read_bytes()
    previous=json.loads((OLD/'verified.json').read_text())
    for n in ['aligned','alias1','missing','alias0']:assert cases[n]['out']==previous['cases'][n]['certified']
    rows=baseline|records
    def cost(roots):
        xs=prior['closure'](rows,roots)
        return [len(xs),sum(rows[i]['physical'] for i in xs),sum(len(rows[i]['direct']) for i in xs)]
    return {'product':PRODUCT,'parent':previous['product'],'sdk':sha((sdk/'lean').read_bytes()),
        'productAuthority':sha(authority.read_bytes()),'modules':records,'audit':audit,'cases':cases,
        'cost':{'Main':cost(['Patchelf.Main']),'proof from Flags':cost(['StoredSource']),
                'Main and checked named client':cost(['Patchelf.Main','NamedCases'])}}

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('sdk',type=Path);p.add_argument('flat',type=Path);args=p.parse_args()
    with tempfile.TemporaryDirectory(prefix='patchelf-named-role-source-') as d:
        r=run(args.sdk.resolve(),args.flat.resolve(),Path(d))
        assert r==json.load(gzip.open(HERE/'verified.json.gz'))
        print(r['cost'])
