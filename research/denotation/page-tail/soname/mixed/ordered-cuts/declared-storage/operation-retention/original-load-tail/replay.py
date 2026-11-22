"""Check the old LOAD suffix denotation on Lean 4.29.1, Linux/AArch64, glibc and 4 KiB pages."""
import argparse
import base64
import gzip
import hashlib
import json
import os
import runpy
from pathlib import Path
import shutil
import subprocess as sp
import sys
import tempfile

HERE = Path(__file__).resolve().parent
REPO = next(p for p in HERE.parents if (p / 'research/current-plan.json').is_file())
STORAGE = HERE.parent.parent
EXPECTED = json.loads(gzip.decompress((HERE / 'checks.json.gz').read_bytes()))
NATIVE = json.loads(gzip.decompress((STORAGE / 'normal-native-d11194a45/main.json.gz').read_bytes()))
HISTORY = json.loads((HERE / 'history.json').read_text())
NEW = ['LoadTail', 'Point', 'Overlay', 'Extensional', 'Cleared', 'Observe', 'OverlayCase', 'Time', 'Prepared', 'PreparedCase']


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def run(args, cwd, env):
    p = sp.run(args, cwd=cwd, env=env, text=True, capture_output=True)
    if p.returncode:
        raise RuntimeError((p.args, p.stdout, p.stderr))
    return p.stdout


def owned_path(n):
    return Path(*n.split('.')).with_suffix('.lean')


def audit(t, base, sdk):
    env = os.environ | dict(LEAN_PATH=f'{t}:{base}', PATH=f"{sdk}:{os.environ['PATH']}")
    graph = {}
    old = json.loads(gzip.decompress((REPO/'research/denotation/page-tail/activated/source-contract/5da-bindings.json.gz').read_bytes()))
    roots = ['Patchelf.CLI.Flags', *HISTORY, *NEW]
    def visit(name):
        if name in graph:
            return
        f = owned_path(name)
        upper = name in NEW or name in HISTORY
        home = t if upper else base
        if upper:
            shutil.copyfile(REPO / HISTORY[name] if name in HISTORY else HERE / f, t / f)
        raw = run([sdk/'lean', '--deps', f], home, env).splitlines()
        deps = []
        for path in map(Path, raw):
            path = path.resolve()
            if path.is_relative_to(sdk.parent/'lib/lean'):
                continue
            parent = base if path.is_relative_to(base) else t
            deps.append('.'.join(path.relative_to(parent).with_suffix('').parts))
        for dep in set(deps):
            visit(dep)
        if upper:
            if name in HISTORY:
                assert sha(t/f) == old[name]['sourceSHA']
            run([sdk/'lean','-DwarningAsError=true','-DmaxHeartbeats=200000','-o',f.with_suffix('.olean'),f],home,env)
        facets = {x:sha((home/f).with_suffix(x)) for x in ['.olean','.ir','.olean.private','.olean.server'] if (home/f).with_suffix(x).exists()}
        row = dict(source=sha(home/f),facets=facets,direct=sorted(set(deps)),lines=len((home/f).read_bytes().splitlines()))
        if not upper:
            ref = NATIVE['modules'][name]
            assert (row['source'],facets,row['direct']) == (ref['sourceSHA'],ref['facets'],sorted(ref['direct'])),name
        graph[name] = row
    for n in roots:
        visit(n)
    for n in ['Extensional','Cleared','Observe','OverlayCase','Time','Prepared','PreparedCase']:
        run([sdk/'leanchecker',n],t,env)
    results = {}
    for root in ['LoadTail','Extensional','Cleared','Overlay','Observe','OverlayCase','Time','Prepared','PreparedCase']:
        def cone(n):
            return {n}.union(*(cone(d) for d in graph[n]['direct']))
        names = cone(root)
        results[root] = [len(names),sum(graph[n]['lines'] for n in names),sum(len(graph[n]['direct']) for n in names)]
    combined = cone('Patchelf.CLI.Flags') | cone('Extensional')
    results['Flags+Extensional'] = [len(combined),sum(graph[n]['lines'] for n in combined),sum(len(graph[n]['direct']) for n in combined)]
    for imported, owners in [(['Extensional','Cleared','Overlay'], list(HISTORY)+NEW[:5]), (['Observe'],['Observe']), (['OverlayCase'],['OverlayCase']), (['Time'],['Time']), (['PreparedCase'],['Prepared','PreparedCase'])]:
        code = 'import Lean\n'+''.join('import '+n+'\n' for n in imported)+'open Lean\nrun_elab do\n  let e ← getEnv\n'
        code += '  let mut count := 0\n  for (n,c) in e.constants.toList do\n    let some i := e.getModuleIdxFor? n | continue\n'
        code += '    if ['+','.join('`'+n for n in owners)+'].contains e.header.moduleNames[i.toNat]! then\n'
        code += '      let ax ← collectAxioms n\n      if c.isUnsafe || ax.any (fun a => ![`propext,`Classical.choice,`Quot.sound].contains a) then throwError "unexpected {n} {ax}"\n      count := count+1\n  logInfo m!"{count}"\n'
        f=t/'Audit.lean';f.write_text(code)
        results['audit '+imported[0]]=int(run([sdk/'lean','-DwarningAsError=true',f],t,env).strip())
    return graph,results,env


def construction(t):
    authority = json.loads(gzip.decompress((HERE.parent/'reached-byte/results.json.gz').read_bytes()))['cases']['original']
    cases = t/'sources'
    cases.mkdir()
    runpy.run_path(str(STORAGE/'cases.py'))['make'](cases)
    original = bytearray((cases/'width96').read_bytes())
    assert original[304] == 1
    original[304] = 0
    assert original == (t/'repaired/input').read_bytes()
    for label,source in [('add-needed','add-needed'),('set-rpath','set-rpath'),('add-fixed','add-fixed'),('rpath-fixed','rpath-fixed')]:
        assert sha(t/'repaired'/label) == authority['results'][source]['sha']
    for verb in ['add-needed','set-rpath']:
        assert sha(t/'repaired'/('cpp-'+verb)) == authority['upstream']['--'+verb]['sha']
    original = bytes(original)
    placed = (t/'repaired/set-rpath').read_bytes()
    added = (t/'repaired/add-needed').read_bytes()
    prior = runpy.run_path(str(HERE.parent/'reached-byte/realize.py'))
    alternative = prior['add_layout'](original, added, placed, b'$ORIGIN/../lib/long-directory-name')
    for output,layout in [('add-fixed',alternative),('rpath-fixed',placed)]:
        assert prior['tail'](original, layout) == (t/'repaired'/output).read_bytes()


def reproduce(t, base, sdk, archive, libdir):
    raw = json.loads(gzip.decompress((HERE/'gnu-bytes.json.gz').read_bytes()))
    for name,h in EXPECTED['files'].items():
        p=t/name
        p.parent.mkdir(parents=True,exist_ok=True)
        if h in raw:
            p.write_bytes(base64.b64decode(raw[h]))
            assert sha(p) == h
    construction(t)
    fd=os.memfd_create('patchelf-d111')
    try:
        with os.fdopen(os.dup(fd),'wb') as dst:
            sp.run(['zstd','-qdc',archive],stdout=dst,check=True)
        binary=Path(f'/proc/self/fd/{fd}')
        assert sha(binary)=='301d185fffaee3da2342a61c22d9dbd75d58fe49202905b8cafa1931538ae3b8'
        req='$ORIGIN/../lib/long-directory-name'
        for name in ['libdl.so.2','libz.so.1.3','libzstd.so.1.5.5']:
            stem='pkg/bin/'+name
            src=t/(stem+'.src')
            shutil.copyfile(libdir/name,src)
            out=t/(stem+'.d111')
            sp.run([binary,'--add-needed',req,'--output',out,src],check=True,pass_fds=(fd,),capture_output=True)
            # The previous owner supplied these two byte-identical outputs.
            shutil.copyfile(out,t/(stem+'.reached'))
        for n,h in EXPECTED['files'].items(): assert sha(t/n)==h,n
        (t/'version').write_bytes(sp.check_output(['git','-C',REPO,'show','d11194a45:version']))
        (t/'MainOnly.lean').write_text('import Patchelf.Main\n')
        for rev,ref in [('d111','d11194a45'),('c623','c623bb2f5'),('9fc','9fc4d09d7')]:
            up=t/rev;up.mkdir()
            env=os.environ|dict(LEAN_PATH=str(up))
            if rev!='d111':
                rows=EXPECTED['upper'][rev]
                for n,rec in NATIVE['modules'].items():
                    if n in rows:continue
                    f=owned_path(n)
                    for ext,h in rec['facets'].items():
                        original=(base/f).with_suffix(ext);assert sha(original)==h
                        link=(up/f).with_suffix(ext);link.parent.mkdir(parents=True,exist_ok=True);link.symlink_to(original)
                order=(['Patchelf.Elf.AArch64EntryByte'] if rev=='9fc' else [])+['Patchelf.CLI.Maps','Patchelf.CLI.RenameNames','Patchelf.CLI.Flags','Patchelf.Main']
                for n in order:
                    f=owned_path(n); (up/f).parent.mkdir(parents=True,exist_ok=True)
                    (up/f).write_bytes(sp.check_output(['git','-C',REPO,'show',ref+':lean/'+str(f)]))
                    assert sha(up/f)==rows[n]['src']
                    run([sdk/'lean','-DwarningAsError=true','-o',f.with_suffix('.olean'),f],up,env)
                    for ext,h in rows[n]['facets'].items():assert sha((up/f).with_suffix(ext))==h
            for name,row in EXPECTED['cli'].items():
                if not name.startswith(rev+'-'):continue
                _,s,v=name.split('-',2)
                src={'input':'repaired/input','orig160':'pkg/bin/orig160','code238':'code238'}[s]
                p=t/'actual';p.unlink(missing_ok=True)
                cmd=[binary] if rev=='d111' else [sdk/'lean','--run','MainOnly.lean']
                r=sp.run(cmd+['--'+v,req,'--output',p,src],cwd=t,capture_output=True,text=True,env=env,pass_fds=(fd,))
                assert (r.returncode,r.stdout,r.stderr,sha(p) if p.exists() else None)==(row['rc'],row['stdout'],row['err'],row['sha']),name
    finally:
        os.close(fd)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    for flag in ('sdk','product','archive'):p.add_argument('--'+flag,type=Path,required=True)
    p.add_argument('--libs',type=Path,default=Path('/lib/aarch64-linux-gnu'))
    a=p.parse_args()
    with tempfile.TemporaryDirectory(prefix='elf-old-load-tail-') as tmp:
        t=Path(tmp);sdk=a.sdk.resolve();base=a.product.resolve()
        graph,cost,env=audit(t,base,sdk)
        assert dict(graph=graph,cost=cost)==json.loads(gzip.decompress((HERE/'bindings.json.gz').read_bytes()))
        reproduce(t,base,sdk,a.archive.resolve(),a.libs)
        installed = runpy.run_path(str(HERE/'installed.py'))['collect'](t/'pkg',strict=False)
        checked = json.loads((HERE/'installed.json').read_text())
        assert installed == {k:v for k,v in checked.items() if not k.endswith('.whole')}
        for k,outs in EXPECTED['groups'].items():
            src,verb=k.split(':')
            args=['OverlayCase.lean'] if verb=='overlay' else ['Observe.lean',verb]
            raw=run([sdk/'lean','--run',*args,src,*outs],t,env)
            assert raw.splitlines()==EXPECTED['probes'][k]['out'],k
        files = ['repaired/'+n for n in ('set-rpath','rpath-fixed','add-needed','add-fixed','cpp-add-needed','cpp-set-rpath')]
        prepared = run([sdk/'lean','--run','PreparedCase.lean','repaired/input',*files],t,env)
        assert prepared==(HERE/'prepared.txt').read_text()
        for name,row in EXPECTED['live'].items():
            p=t/'pkg/bin'/Path(name).name
            if (t/name)!=p:shutil.copyfile(t/name,p)
            p.chmod(0o755)
            rc=sp.run([p],capture_output=True,timeout=5).returncode
            guest=sp.check_output([sys.executable,'-IS',HERE.parent/'reached-byte/guest.py',p],text=True)
            r=json.loads(guest);assert (rc,r['byte'],r['provider'])==(row['exit'],row['open'],row['provider']),name
        print(cost)

if __name__=='__main__':
    main()
