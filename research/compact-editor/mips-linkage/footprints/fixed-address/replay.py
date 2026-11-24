"""Cold candidate, equations, and optionally the same GNU cross-libc processes."""
import argparse
import io
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile
from tempfile import TemporaryDirectory

here = Path(__file__).resolve().parent
parser = argparse.ArgumentParser()
parser.add_argument('sdk', type=Path, help='Lean 4.36.0-rc2 bin directory')
parser.add_argument('--qemu', type=Path, help='QEMU bin directory containing sh4, sparc32plus and alpha')
parser.add_argument('--debs', type=Path, help='directory containing the three named Ubuntu cross libc debs')
args = parser.parse_args()
sdk = args.sdk.resolve()
repo = subprocess.check_output(['git', '-C', here, 'rev-parse', '--show-toplevel'], text=True).strip()
env = dict(os.environ, PATH=f"{sdk}:{os.environ['PATH']}")
pin = 'dddfd3e8ff7a36963247fffe8920ee9b97792136'
with TemporaryDirectory(prefix='elf-fixed-plt-') as tmp:
    d = Path(tmp)
    editor = d / 'editor'
    files = subprocess.check_output(['git', '-C', repo, 'archive', pin, 'editor'])
    with tarfile.open(fileobj=io.BytesIO(files)) as archive:
        archive.extractall(d, filter='data')
    run = lambda *cmd, cwd=editor: subprocess.run(cmd, cwd=cwd, env=env, check=True)
    native = editor / '.lake/build/bin/patchelf'
    run(sdk/'lake', 'build', 'patchelf')
    shutil.copy2(native, d/'base')
    shutil.copyfile(editor/'Editor/Dynamic.lean', d/'prior.lean')
    run('patch', '-p1', '--fuzz=0', '-i', here/'fixed.patch', cwd=d)
    run(sdk/'lake', 'build', 'patchelf')
    shutil.copyfile(here/'equations.lean.inc', d/'equations')
    run(sys.executable, here/'audit.py', d)
    lib = editor / '.lake/build/lib/lean'
    env['LEAN_PATH'] = str(lib)
    run(sdk/'lean', '-DwarningAsError=true', '-DmaxHeartbeats=800000', '-o', lib/'Review.olean', 'Review.lean')
    run(sdk/'leanchecker', 'Review')
    if bool(args.qemu) != bool(args.debs):
        parser.error('--qemu and --debs must be supplied together')
    if args.qemu:
        for package in ['libc6-sh4-cross','libc6-sparc-sparc64-cross','libc6.1-alpha-cross']:
            run('dpkg-deb', '-x', args.debs.resolve()/f'{package}_2.39-0ubuntu8.2cross1_all.deb', d/'sys')
        for a in ['sh4','sparc','alpha','ia64']:
            file = subprocess.check_output(['git','-C',repo,'show',f'2b4b49d36:tests/no-rpath-prebuild/no-rpath-{a}'])
            (d/a).write_bytes(file)
            (d/a).chmod(0o755)
        run(sys.executable, here/'guests.py', d, args.qemu.resolve())
