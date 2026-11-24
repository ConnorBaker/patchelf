"""Cold compare the complete editor, public proof roots, prior domains, and two real ELF consumers."""
from pathlib import Path
from tempfile import TemporaryDirectory
import hashlib
import os
import re
import shutil
import struct
import subprocess
import tarfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
REV = 'f7763fd31721a74a294615d9f3f6bb98454c3d1c'
NATIVE = '1cf8e4d176e38dfec5c6418275611ca11e3f43abab9e2102e627e03dfea35a60'
BATTERIES = '4af7237d146261353907b06a01b6f3fc06cfa067'


def run(*args, cwd=None, env=None, data=None):
    p = subprocess.run(args, cwd=cwd, env=env, input=data, capture_output=True)
    if p.returncode:
        raise RuntimeError(f'{args}: {(p.stdout+p.stderr).decode(errors="replace")[-7000:]}')
    return p.stdout


def lines(path):
    return len(path.read_bytes().splitlines())


def proof_roots(editor, cwd, env):
    text = (editor/'proofs/Audit.lean').read_text()
    source = text[text.index('let roots :='):text.index('unless (← collectAxioms')]
    roots = re.findall(r'``([A-Za-z0-9_.]+)', source)
    assert len(roots) == len(set(roots)) == 33
    probe = 'import Audit\nopen Lean in\nrun_meta do\n'
    probe += '  for root in ['+', '.join('``'+r for r in roots)+'] do\n'
    probe += '    let v ← getConstInfo root\n'
    probe += '    let d ← IO.Process.run {cmd := "sha256sum"} (some (repr v.type).pretty)\n'
    probe += '    IO.println s!"root {root} {(d.splitOn " ").head!}"\n'
    (cwd/'Roots.lean').write_text(probe)
    log = run('lean','-DwarningAsError=true','-DmaxHeartbeats=200000','Roots.lean',cwd=cwd,env=env)
    out = dict(line[5:].split() for line in log.decode().splitlines() if line.startswith('root '))
    assert len(out) == 33
    return out


def cost(editor, paths, env):
    inputs = set(editor.parent/p for p in paths)
    lc = editor/'lakefile.lean'
    client = set(p for p in inputs if p.is_relative_to(editor/'proofs') and p.suffix == '.lean' and p.name != 'Audit.lean')
    product = set(p for p in inputs if p.suffix == '.lean' and not p.is_relative_to(editor/'proofs') and p != lc)
    pending = [editor/'Main.lean']
    actual = set()
    lib = editor/'.lake/build/lib/lean'
    while pending:
        p = pending.pop()
        if p in actual: continue
        actual.add(p)
        ds = map(Path,run('lean','--deps',p,cwd=editor,env=env).decode().splitlines())
        pending.extend(editor/d.relative_to(lib).with_suffix('.lean') for d in ds if d.is_relative_to(lib))
    assert actual <= product
    return tuple(sum(map(lines,group)) for group in (actual,product-actual,client))


def packages(editor, work, env):
    so = work/'objects'
    so.mkdir()
    def cc(path, body, *args):
        run('cc','-fuse-ld=bfd','-shared','-nostdlib','-fPIC','-x','c','-','-x','none',*args,'-o',path,cwd=so,data=body.encode())
    cc('libprovider.so','int provided(void){return 42;}','-Wl,-soname,libprovider.so')
    exe = editor/'.lake/build/bin/patchelf'
    print(run('cc','--version').decode().splitlines()[0],run('ld.bfd','--version').decode().splitlines()[0])
    for spare,protection,code in ((0,"relro","noseparate-code"),(0,"norelro","noseparate-code"),
                                 (0,"norelro","separate-code"),(4,"relro","noseparate-code")):
        file = so/f'input-{spare}-{protection}-{code}.so'
        cc(file,'extern int provided(void); int answer(void){return provided();}',
           f'-Wl,-z,now,-z,{protection},-z,{code},--spare-dynamic-tags={spare},-soname,AXX.so','-L.','-lprovider')
        data = bytearray(file.read_bytes())
        off, = struct.unpack_from('<Q',data,40)
        n, = struct.unpack_from('<H',data,60)
        sh = next(x for i in range(n) if (x:=struct.unpack_from('<II4QII2Q',data,off+64*i))[1] == 6)
        rows = list(struct.iter_unpack('<QQ',data[sh[4]:sh[4]+sh[5]]))
        stop = next(i for i,(k,v) in enumerate(rows) if k == 0)
        assert len(rows)-stop-1 == spare
        struct.pack_into('<Q',data,sh[4]+16*stop+8,133)
        file.write_bytes(data)
        print(file.name,hashlib.sha256(data).hexdigest())
        def lean(main,*args):
            return run('lean','-DwarningAsError=true','-DmaxHeartbeats=200000','--run',HERE/main,*args,cwd=so,env=env).decode()
        observed = lean('Probe.lean',file)
        print(f'GNU --spare-dynamic-tags={spare}, {protection}, {code}\n'+observed,end='')
        assert observed.count('reread stop some (0, 133)') == (4 if spare else 1)
        assert observed.count('refused') == (0 if spare else 3)
        for option in ('--no-default-lib','--add-debug-tag'):
            target = so/(option+'.so')
            if option == '--add-debug-tag' and not spare and (protection == 'relro' or code == 'noseparate-code'):
                target.write_bytes(b'sentinel')
                r = subprocess.run([exe,option,'--output',target,file],capture_output=True)
                reason = ('changed post-startup DYNAMIC permissions' if protection == 'relro' else
                          'no unowned affine program table on the header LOAD page')
                assert r.returncode and r.stderr.decode() == f'patchelf: {reason}\n'
                assert target.read_bytes() == b'sentinel'
                print('ordinary DEBUG refused:',reason,'(output retained)')
                continue
            run(exe,option,'--output',target,file)
            assert run(exe,'--print-needed',target) == b'libprovider.so\n'
            assert run(exe,'--print-soname',target) == b'AXX.so\n'
            reread = lean('Probe.lean',option,file,target).strip()
            assert reread.endswith('some (0, 133)')
            print(f'{option} ordinary success',hashlib.sha256(target.read_bytes()).hexdigest(),reread)
        if spare:
            changed = so/'changed.so'
            msg = lean('Names.lean',file,changed,str(data.index(b'AXX.so\0')))
            print(msg,end='')
            assert run(exe,'--print-soname',changed) == b'BXX.so\n'
            assert run(exe,'--print-needed',changed) == b'libprovider.so\n'


def compare(work):
    archive = work/'frozen.tar'
    run('git','archive',REV,'-o',archive,'editor',cwd=ROOT)
    with tarfile.open(archive) as f:
        f.extractall(work,filter='data')
    archive.unlink()
    editor = work/'editor'
    dep = editor/'proofs/.lake/packages/batteries'
    dep.parent.mkdir(parents=True)
    local = ROOT/'editor/proofs/.lake/packages/batteries'
    assert run('git','rev-parse','HEAD',cwd=local).decode().strip() == BATTERIES
    run('git','clone','-q','--shared',local,dep)
    run('git','checkout','-q',BATTERIES,cwd=dep)
    audit_tests = work/'test'
    audit_tests.mkdir()
    env = dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[audit_tests,editor/'proofs/.lake/build/lib/lean',
        editor/'.lake/build/lib/lean',dep/'.lake/build/lib/lean'])))
    assert '4.36.0-rc2' in run('lean','--version').decode()
    paths = set(run('git','ls-tree','-r','--name-only',REV,'editor',cwd=ROOT).decode().splitlines())
    additions = {'editor/proofs/RowAction.lean', 'editor/proofs/Insertion.lean'}
    def build():
        run('lake','build','patchelf',cwd=editor)
        run('lake','-d','proofs','build',cwd=editor)
        assert hashlib.sha256((editor/'.lake/build/bin/patchelf').read_bytes()).hexdigest() == NATIVE
    build()
    old_cost = cost(editor,paths,env)
    old_types = proof_roots(editor,audit_tests,env)
    run('patch','--batch','-p1','-i',HERE/'candidate.patch',cwd=work)
    # Compile the old-domain migrations using baseline proofs exactly as originally built.
    for name in ('RowAction','Insertion','FlagDomain','CutDomain'):
        src = (editor/'proofs'/f'{name}.lean') if name in ('RowAction','Insertion') else (HERE/f'{name}.lean')
        shutil.copyfile(src,audit_tests/f'{name}.lean')
        run('lean','-DwarningAsError=true','-DmaxHeartbeats=200000','-o',name+'.olean',name+'.lean',cwd=audit_tests,env=env)
    print('All previous FLAGS and SourceCut entries map to the same publication.')
    # Never import these prior-baseline facets for candidate verification.
    shutil.rmtree(audit_tests)
    audit_tests.mkdir()
    build()
    new_cost = cost(editor,paths|additions,env)
    new_types = proof_roots(editor,audit_tests,env)
    both = new_types.keys() & old_types.keys()
    same = {k for k in both if new_types[k] == old_types[k]}
    changed = sorted(both - same)
    print(f'{len(same)}/33 identical; other types {changed}; new {sorted(new_types.keys()-both)}')
    assert len(same) == 30 and changed == ['CommandLaw.noDefaultLib_existing','CommandLaw.noDefaultLib_mode']
    assert old_cost == (4075,656,2340) and new_cost == (4075,331,2468)
    print('Base and projected whole costs (runtime, product proofs, registered clients)',old_cost,new_cost)
    print('Native matched',NATIVE)
    math = Path(os.environ.get('MATHLIB',str(ROOT.parent/'mathlib4')))
    assert run('git','rev-parse','HEAD',cwd=math).decode().strip() == '25af27fb7047bced697eba2c9c7932584be12c21'
    assert run('git','rev-parse','HEAD',cwd=math/'.lake/packages/batteries').decode().strip() == BATTERIES
    # Several transitive Mathlib modules need Batteries beyond the two modules the editor builds.
    math_path = run('lake','env','printenv','LEAN_PATH',cwd=math).decode().strip()
    math_env = dict(env,LEAN_PATH=math_path+os.pathsep+env['LEAN_PATH'])
    run('lean','-DwarningAsError=true','-DmaxHeartbeats=200000',HERE/'Address.lean',cwd=audit_tests,env=math_env)
    print('Mathlib Set.piecewise agrees with source byte paint at every address')
    packages(editor,work,env)


if __name__ == '__main__':
    with TemporaryDirectory(prefix='patchelf-source-projection-') as path:
        compare(Path(path))
