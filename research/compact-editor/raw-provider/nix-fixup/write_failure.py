"""A changed fitting input reaches an actual failed publication through the hook."""
import os
from pathlib import Path
import shutil
import subprocess
import sys

s = Path(sys.argv[1]).resolve()
pkg = s / 'denied'
pkg.mkdir()
target = pkg / 'engine.so'
shutil.copy2(s / 'pack/RUNPATH.so', target)
original = target.read_bytes()
os.utime(target, (1000000000, 1000000000))
target.chmod(0o444)
tool = s / 'pack/RUNPATH-lean-tools'
log = s / 'denied-args'
syscalls = s / 'denied-calls'
assert os.geteuid() != 0, 'run this file-permission comparison as an ordinary user'
env = dict(os.environ, PATH=str(tool) + ':' + os.environ['PATH'], TRACE=str(log),
           PATCH=str(s / 'editor/.lake/build/bin/patchelf'))
proc = subprocess.run(['strace', '-f', '-qq', '-s', '350', '-e', 'trace=%file', '-o', syscalls,
                       'bash', '-c', 'source "$1/predicate.sh"; source "$1/hook.sh"; prefix="$2"; eval "${fixupOutputHooks[0]}"',
                       'sh', s, pkg], capture_output=True, text=True, env=env)
assert log.read_text().splitlines() == ['--shrink-rpath', str(target), 'status 1'] and proc.returncode == 0
calls = syscalls.read_text().splitlines()
winner = next(i for i,line in enumerate(calls) if str(s / 'pack/winner/libfit.so') in line)
write = next(i for i,line in enumerate(calls) if str(target) in line and 'O_TRUNC' in line and 'EACCES' in line)
assert winner < write and target.read_bytes() == original and target.stat().st_mtime == 1000000000
assert proc.stderr
print('RUNPATH provider hit, publication open denied, child 1, hook 0, original bytes and mtime:', proc.stderr.strip())
