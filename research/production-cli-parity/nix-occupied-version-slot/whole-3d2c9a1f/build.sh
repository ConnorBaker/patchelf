#!/usr/bin/env bash
set -eu
W=$(dirname "$(realpath "$0")")
cd "$W"
pin=$1
base=/tmp/patchelf-chooser-retained-data-evzw7vv1/repo/lean
repo=/home/connorbaker/Packages/patchelf
sdk=/home/connorbaker/.cache/patchelf-research/sdk-recovery-20261120/lean-4.29.1-linux_aarch64
git -C "$repo" worktree add --no-checkout --detach "$W/repo" "$pin"
git -C "$W/repo" sparse-checkout set --cone lean
git -C "$W/repo" checkout --detach "$pin"
cp -a --reflink=auto "$base/.lake" repo/lean/
python3 - "$base" "$W/repo/lean" <<'PY'
from pathlib import Path
import sys,os,json
a,p=map(Path,sys.argv[1:]);s={z['name']:z for f in (p/'.lake/build/ir').rglob('*.setup.json') for z in [json.loads(f.read_bytes())]};changed=set()
for n in s:
 f=Path(n.replace('.','/')+'.lean');q=p/f;b=a/f
 if q.read_bytes()!=b.read_bytes():changed.add(n)
 else:os.utime(q,ns=(b.stat().st_atime_ns,b.stat().st_mtime_ns))
fresh={n for n,d in s.items()if n in changed or changed.intersection(d['importArts'])}
assert changed and fresh
for n in sorted(fresh):
 for root in (p/'.lake/build/lib/lean',p/'.lake/build/ir'):
  f=root/n.replace('.','/')
  for out in f.parent.glob(f.name+'.*'):
   if out.is_file():out.unlink()
for f in (p/'.lake/build/bin').glob('patchelf*'):
 if f.is_file():f.unlink()
(p.parent.parent/'reverse.json').write_text(json.dumps({'changed':sorted(changed),'sourceReverse':sorted(fresh)},indent=2)+'\n')
PY
cd "$W/repo/lean"
export PATH="$sdk/bin:$PATH"
"$sdk/bin/lake" build > "$W/native.log" 2>&1
install -m 0555 .lake/build/bin/patchelf "$W/frozen"
python3 "$W/bind.py" "$pin" > "$W/binder.log" 2>&1
