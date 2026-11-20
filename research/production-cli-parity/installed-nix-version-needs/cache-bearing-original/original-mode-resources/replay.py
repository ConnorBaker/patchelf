"""Rebuild the mode resources and their cache-role clients with a supplied registered parent."""
from pathlib import Path
import argparse
import os
import shutil
import subprocess

parser = argparse.ArgumentParser(description=__doc__)
for option in ('repo', 'sdk', 'parent', 'output'):
    parser.add_argument('--' + option, required=True)
args = parser.parse_args()
repo = Path(args.repo).resolve()
sdk = Path(args.sdk).resolve()
dest = Path(args.output).resolve()
dest.mkdir(parents=True, exist_ok=False)
here = Path(__file__).resolve().parent
env = os.environ | {'LEAN_PATH': str(dest) + ':' + args.parent, 'PATH': str(sdk / 'bin') + ':' + os.environ['PATH']}
cross = 'research/production-cli-parity/installed-nix-version-needs/cache-bearing-original/source-acquisition/'
order = (
    'CrossHash CrossCounts CrossResource CrossRows CrossActive CrossStrings CrossNames CrossSymbols '
    'CrossSymbolSource CrossRole ForceRole ForceRoleJudge LinkedPair RuntimePair CrossRoleList CrossWorlds '
    'CrossLinked CrossLinkedLists CrossSemantics CrossAcquire FixedSchedules PairedWorlds SelectSchedules SourceModePair'
).split()
for n in order:
    source = dest / (n + '.lean')
    local = here / 'src' / source.name
    if local.is_file():
        shutil.copyfile(local, source)
    else:
        group = 'ordered-effects' if n in ('CrossWorlds', 'CrossLinked', 'CrossLinkedLists', 'CrossSemantics', 'CrossAcquire') else 'cross-layers'
        path = cross + group + '/source/' + source.name
        source.write_bytes(subprocess.check_output(['git', '-C', repo, 'show', 'fefd06e7:' + path]))
    subprocess.run([sdk / 'bin/lean', '-DwarningAsError=true', '-o', n + '.olean', source.name], cwd=dest, env=env, check=True)
subprocess.run([sdk / 'bin/lean', '--run', here / 'controls/Cases.lean'], cwd=dest, env=env, check=True)
subprocess.run([sdk / 'bin/leanchecker', 'SourceModePair'], cwd=dest, env=env, check=True)
