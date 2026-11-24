"""Replay original-source and finite-package statements with Lean 4.36.0-rc2."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import sys
import tempfile
from types import SimpleNamespace

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from packages import native_case
from cli import check


def fixture(path, output):
    """Quote original bytes by value, using balanced appends and zero runs."""
    raw = path.read_bytes()
    assert hashlib.sha256(raw).hexdigest() == 'bf5dddd33c43460dfbf0b33de30aa1121a15f42049084980d6c5cb91c7ff21e0'
    chunks = []
    for group in re.split(b'(\x00{16,})', raw):
        if group and not any(group):
            chunks.append(f'⟨Array.replicate {len(group)} 0⟩')
        else:
            chunks.extend('⟨#['+','.join(map(str,group[i:i+64]))+']⟩' for i in range(0,len(group),64))
    def append(nodes):
        if len(nodes) == 1: return nodes[0]
        i = len(nodes)//2
        return '('+append(nodes[:i])+' ++ '+append(nodes[i:])+')'
    lines = ['import Editor.Dynamic', 'namespace StoredFixture']
    lines.extend(f'private def c{i} : ByteArray := {x}' for i,x in enumerate(chunks))
    lines.extend(['def original := '+append([f'c{i}' for i in range(len(chunks))]), 'end StoredFixture'])
    output.write_text('\n'.join(lines)+'\n')


def singleton(work, args):
    registry = runpy.run_path(str(HERE.parents[2]/'resolution-note/repeat/replay.py'))
    release = registry['read_release']('singleton-name')
    lib = registry['current_library'](args.library and args.library.resolve(), work, release)
    for name, digest in release['interfaces'].items():
        registry['checked'](lib/name, digest)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [work, lib])))
    tool = 'Batteries/Tactic/OpenPrivate'
    source = subprocess.check_output(['git', '-C', args.batteries, 'show', release['batteries']+':'+tool+'.lean'])
    (work/tool).parent.mkdir(parents=True)
    (work/(tool+'.lean')).write_bytes(source)
    for name in ['Page.lean', 'Stored.lean']:
        shutil.copyfile(HERE/name, work/name)
    subprocess.run(['patch', '--batch', '--fuzz=0', '-p0', '-i', HERE/'singleton.patch'], cwd=work, check=True)
    registry['checked'](work/'Page.lean', 'c9fca95a3c8c91441b4877b3481d77caaf71efe73402dce06b25016ff55616a9')
    registry['checked'](work/'Stored.lean', '7606a9fe4a3c3f4a50eea4e8577cc8c464e4b7c1c2a6f07975fe8dd2f40a32b5')
    roots = ['StoredPath.residentPage', 'StoredPath.Original.bodies', 'StoredPath.Original.winner']
    (work/'Audit.lean').write_text('import Stored\n'+''.join('#print axioms '+root+'\n' for root in roots))
    for name in [tool, 'Page', 'Stored']:
        subprocess.run(['lean', '-DwarningAsError=true', '-o', name+'.olean', name+'.lean'], cwd=work, env=env, check=True)
    audit = subprocess.check_output(['lean', '-DwarningAsError=true', '-o', 'Audit.olean', 'Audit.lean'],
                                    cwd=work, env=env, text=True)
    assert audit.splitlines() == [f"'{r}' depends on axioms: [propext, Classical.choice, Quot.sound]" for r in roots]
    print(audit, end='', flush=True)
    if args.kernel:
        subprocess.run(['leanchecker', '--fresh', 'Audit'], cwd=work, env=env, check=True)


def replay(work, args):
    parent = runpy.run_path(str(HERE.parent / 'replay.py'))
    parent['run'](work, SimpleNamespace(batteries=args.batteries,kernel=False,library=args.library,cases=False))
    env = dict(os.environ, LEAN_PATH=str(work))
    def run(cmd, **kw):
        return subprocess.run(cmd, cwd=work, env=env, check=True, **kw)
    native = args.native and args.native.resolve()
    if native:
        assert hashlib.sha256(native.read_bytes()).hexdigest() == '515566010fb0ac5786266efc54fe4fd5b84c9c3a5402e2988ce2c187204450ff'
    native_case(work, env, native)
    src = work/'registered.so'
    fixture(src, work/'Fixture.lean')
    for module in ['Page','Stored','Fixture','Finite']:
        if module != 'Fixture': shutil.copyfile(HERE/(module+'.lean'),work/(module+'.lean'))
        run(['lean','-DwarningAsError=true','-DmaxHeartbeats=200000','-o',module+'.olean',module+'.lean'])
    audit = ['import Stored','import Finite',
             '#print axioms StoredPath.Original.bodies','#print axioms StoredPath.Original.winner',
             '#print axioms StoredPath.residentPage','#print axioms StoredFixture.allStored',
             '#guard (StoredFixture.suffixes StoredFixture.original).length == 83']
    (work/'AxiomCheck.lean').write_text('\n'.join(audit)+'\n')
    run(['lean','-o','AxiomCheck.olean','AxiomCheck.lean'])
    if args.kernel: run(['leanchecker','--fresh','AxiomCheck'])
    for srcname, front in [('registered.so','DYNAMIC prefix changes a retained reader'),('control.so','Except.ok ()')]:
        actual = run(['lean','--run',HERE/'Qualify.lean',srcname,'/foo'],capture_output=True,text=True).stdout.strip()
        print(actual, flush=True)
        assert '109: terminal authorized' in actual and front in actual
    if native: check(work,src,native,HERE.parents[1]/'active-storage/replay.py')
    if args.kernel_control:
        base = (work/'Finite.lean').read_text().split('private theorem finiteCertificate')[0]
        for name, target in [('One','(checkOne original "/foo".toUTF8).isSome'),
                             ('All','(suffixes original).all (fun p => (checkOne original p).isSome)')]:
            control = name+'Control.lean'
            (work/control).write_text(base+f'example : {target} := by decide +kernel\nend StoredFixture\n')
            try:
                proc = subprocess.run(['lean','-M','1000',control],cwd=work,env=env,timeout=25,capture_output=True,text=True)
                print(name,proc.returncode,proc.stdout.strip(),proc.stderr.strip(),flush=True)
            except subprocess.TimeoutExpired: print(name,'25-second bound reached',flush=True)


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--library',type=Path)
    p.add_argument('--batteries',type=Path,default=Path.home()/'Packages/mathlib4/.lake/packages/batteries')
    p.add_argument('--native',type=Path)
    p.add_argument('--kernel',action='store_true')
    p.add_argument('--kernel-control',action='store_true')
    p.add_argument('--singleton',action='store_true',help='verify the reusable resident-name proof against 5badb5b09')
    args = p.parse_args()
    with tempfile.TemporaryDirectory(prefix='stored-path-replay-') as tmp:
        (singleton if args.singleton else replay)(Path(tmp), args)
