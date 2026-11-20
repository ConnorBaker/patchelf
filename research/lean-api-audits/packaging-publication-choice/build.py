"""Build the private proof and IO harness from registered source on one coherent product."""
import argparse
import os
from pathlib import Path
import subprocess

p = argparse.ArgumentParser()
p.add_argument('repo', type=Path, help='Git worktree containing the tested product revision')
p.add_argument('product', type=Path, help='its fully built lean/ project')
p.add_argument('lean', type=Path, help='the pinned Lean 4.29.1 executable')
p.add_argument('out', type=Path, help='new, empty research build directory')
a = p.parse_args()
repo, product, lean, out = [x.resolve() for x in [a.repo, a.product, a.lean, a.out]]
out.mkdir(parents=True, exist_ok=False)
docs = Path(__file__).resolve().parent
inputs = [
    ('NoteMemoryView', 'd75d6b3c', 'research/production-cli-parity/path-version-needs/installed-source-frame/virtual/source'),
    ('ProjectedSpellingPool', 'd75d6b3c', 'research/production-cli-parity/path-version-needs/installed-source-frame/virtual/source'),
    ('LiveNameInfix', '352957d4', 'research/production-cli-parity/nix-live-name-infix'),
    ('ReferenceCover', '557b3cc4', 'research/production-cli-parity/nix-cleanup-reference-coverage'),
    ('Apps', '02eed345', 'research/production-cli-parity/runtime-path-stop/nix-path-cleanup/application-watch/src')
]
env = dict(os.environ, LEAN_PATH=os.pathsep.join(str(d) for d in
           [out, product/'.lake/build/lib/lean', product/'.lake/packages/Cli/.lake/build/lib/lean']))
for name, rev, path in inputs:
    (out/f'{name}.lean').write_bytes(subprocess.check_output(
        ['git', '-C', repo, 'show', f'{rev}:{path}/{name}.lean']))
main = ['PackageWatch','AppReference','PublicChoice','WatchMain']
comparison = ['PackageDecision','DirectDecision','WPDecision','Conflict','Trial','Inventory']
for name in comparison:
    (out/f'{name}.lean').write_bytes((docs/'proof-comparison'/f'{name}.lean').read_bytes())
for name in main:
    (out/f'{name}.lean').write_bytes((docs/f'{name}.lean').read_bytes())
for name in [x[0] for x in inputs] + main + comparison:
    subprocess.run([lean, '-DwarningAsError=true', '-o', f'{name}.olean', f'{name}.lean'],
                   cwd=out, env=env, check=True)
import shlex
(out/'check').write_text('#!/bin/sh\nexport LEAN_PATH='+shlex.quote(env['LEAN_PATH'])+
                         '\nexec '+shlex.quote(str(lean))+' -DwarningAsError=true "$@"\n')
(out/'check').chmod(0o755)
