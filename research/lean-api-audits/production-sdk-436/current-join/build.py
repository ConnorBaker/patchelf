"""Create an isolated migration checkout. No existing selected checkout is edited."""
import argparse, gzip, subprocess
from pathlib import Path
p = argparse.ArgumentParser()
for name in ('repo', 'sdk', 'work'):
    p.add_argument('--' + name, type=Path, required=True)
a = p.parse_args()
packet = Path(__file__).resolve().parent
assert not a.work.exists(), 'use a fresh work directory'
def run(args, cwd=None):
    subprocess.run([str(x) for x in args], cwd=cwd, check=True)
run(['git', '-C', a.repo, 'worktree', 'add', '--detach', a.work,
     'c7e8e2344a0999bea525afee678aff1b0bfcfadd'])
subprocess.run(['git', 'apply', '-'], cwd=a.work,
               input=gzip.decompress((packet / 'migration.patch.gz').read_bytes()), check=True)
run([a.sdk / 'bin/lean', '--version'])
run([a.sdk / 'bin/lake', 'update'], a.work / 'lean')
run([a.sdk / 'bin/lake', 'build'], a.work / 'lean')
run([a.sdk / 'bin/lake', 'env', 'lean', packet / 'AuditCLI.lean'], a.work / 'lean')
run([a.sdk / 'bin/lake', 'env', 'lean', packet / 'KernelBitwiseMinimal.lean'], a.work / 'lean')
