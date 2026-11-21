"""Audit and replay the two changed product modules on a bound 799 compiler prefix."""
import argparse, gzip, hashlib, json, os, subprocess, tempfile
from pathlib import Path

PRODUCT='b3161f4f3427251bb10bb3b412d6a84dc3464841'
PARENT='799efe3a1f77424fc789f32306d92614eef00b1b'
RECORD='f5b0bf4a:research/production-cli-parity/foreign-official-mips-pages/same-spelling-mode/bindings.json.gz'
FRESH=('Patchelf.CLI.Flags','Patchelf.Main')
def hashfile(path):return hashlib.sha256(path.read_bytes()).hexdigest()
def replay(a,t):
    git=lambda *cmd:subprocess.check_output(['git','-C',a.repo,*cmd])
    prev=json.loads(gzip.decompress(git('show',RECORD)))
    lib=t/'lib';lib.mkdir()
    for path in a.base.rglob('*'):
        dest=lib/path.relative_to(a.base)
        if path.is_dir():dest.mkdir(exist_ok=True)
        elif not any(dest.name.startswith(n.split('.')[-1]+'.') and
                     dest.parent==lib/Path(*n.split('.')[:-1]) for n in FRESH):dest.symlink_to(path)
    env=dict(os.environ,LEAN_PATH=str(lib),PATH=str(a.sdk)+':'+os.environ['PATH'])
    (t/'version').write_bytes(git('show',PRODUCT+':version'))
    rows={};facets={};deps={}
    for name,base in prev.items():
        rel=Path(*name.split('.'))
        for facet in ('olean','ir'):
            assert hashfile(a.base/rel.with_suffix('.'+facet))==base[facet],(name,facet)
        if not name.startswith('Cli.'):
            src=git('show',PRODUCT+':lean/'+str(rel)+'.lean')
            if name!='Patchelf.CLI.Flags':assert hashlib.sha256(src).hexdigest()==base['source'],name
            f=t/'lean'/rel.with_suffix('.lean');f.parent.mkdir(parents=True,exist_ok=True);f.write_bytes(src)
        else:
            f=a.cli/rel.with_suffix('.lean')
            assert hashfile(f)==base['source']
        deps[name]=f
    for name in FRESH:
        rel=Path(*name.split('.')); setup=json.loads(gzip.decompress(Path(__file__).with_name('setups.json.gz').read_bytes()))[name]
        for dep,arts in setup['importArts'].items():
            if dep in prev:setup['importArts'][dep]=[str(lib/Path(*dep.split('.')).with_suffix(''))+p[p.index('.olean'):] if '.olean' in p else str(lib/Path(*dep.split('.')).with_suffix('.ir')) for p in arts]
        setupfile=t/(name+'.json');setupfile.write_text(json.dumps(setup))
        subprocess.run([a.sdk/'lean','-DwarningAsError=true','--root',t/'lean','--setup',setupfile,'-o',lib/rel.with_suffix('.olean'),deps[name]],env=env,cwd=t,check=True)
        facets[name]={ext:hashfile(lib/rel.with_suffix('.'+ext)) for ext in ('olean','olean.private','olean.server','ir')}
    for name,f in deps.items():
        b=f.read_bytes();rel=Path(*name.split('.'))
        actual=subprocess.check_output([a.sdk/'lean','--deps',f],env=env,cwd=t).decode().splitlines()
        imports={'.'.join(Path(p).relative_to(lib).with_suffix('').parts):hashfile(Path(p)) for p in actual if p.startswith(str(lib)+'/')}
        row=dict(source=hashfile(f),physical=len(b.splitlines()),nonblank=sum(bool(x.strip()) for x in b.splitlines()),
                 olean=hashfile(lib/rel.with_suffix('.olean')),ir=hashfile(lib/rel.with_suffix('.ir')),imports=imports)
        assert imports.keys()==prev[name]['imports'].keys()
        if name not in FRESH:assert row==prev[name],name
        rows[name]=row
    assert all(rows[k]['olean']==h for v in rows.values() for k,h in v['imports'].items())
    law=t/'Law.lean';law.write_bytes(Path(__file__).with_name('Law.lean').read_bytes())
    subprocess.run([a.sdk/'lean','-DwarningAsError=true','-o','Law.olean',law],cwd=t,env=env,check=True)
    subprocess.run([a.sdk/'leanchecker','Law'],cwd=t,env=dict(env,LEAN_PATH=str(t)+':'+str(lib)),check=True)
    return dict(product=PRODUCT,parent=PARENT,rows=rows,fresh=facets,proof=hashfile(t/'Law.olean'))
if __name__=='__main__':
    p=argparse.ArgumentParser()
    for n in ('repo','base','cli','sdk','report'):p.add_argument('--'+n,required=True,type=Path)
    a=p.parse_args()
    with tempfile.TemporaryDirectory() as d:report=replay(a,Path(d))
    a.report.write_bytes(gzip.compress(json.dumps(report,sort_keys=True).encode(),mtime=0))
