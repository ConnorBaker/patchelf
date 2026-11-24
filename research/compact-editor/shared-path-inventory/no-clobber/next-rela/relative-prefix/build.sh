#!/usr/bin/env bash
set -eu
: "${PROJECT_ROOT:?point to the Lean patchelf checkout}"
: "${NIX_SCANNER:?provide a native scanForReferences driver as in editor/README.md}"
packet=$(cd "$(dirname "$0")" && pwd)
export TMP_REVIEW="$(mktemp -d)"
trap 'rm -rf -- "$TMP_REVIEW"' EXIT
d="$TMP_REVIEW"
git -C "$PROJECT_ROOT" archive 37d4007d6 editor | tar -xC "$d"
(cd "$d/editor" && lake build patchelf)
cp "$d/editor/.lake/build/bin/patchelf" "$d/selected-native"
export LEAN_PATH="$d/editor/.lake/build/lib/lean"
export PYTHONPATH="$PROJECT_ROOT/editor/tests"
python3 -Bc 'from comparison import upstream; import os; from pathlib import Path; upstream(Path(os.environ["TMP_REVIEW"]))'
cp "$PROJECT_ROOT/tests/shared-rpath.c" "$d/shared-rpath.c"
(cd "$d" && gcc "-fdebug-prefix-map=$d=/tmp/patchelf-final-options.YWDr6j6L/src/tests" -fpic -g -O2 -c shared-rpath.c -o shared-rpath.o)
(cd "$d" && gcc -fpic -g -O2 -Wl,--disable-new-dtags -shared -L. -Wl,-rpath=a_symbol_name -o stock.so shared-rpath.o)
for module in RelativePrefix KeepPrefix; do
  cp "$packet/$module.lean" "$d/editor/Editor/"
  git -C "$PROJECT_ROOT" show 37d4007d6:editor/Main.lean > "$d/editor/Main.lean"
  python3 - "$d/editor/Main.lean" "$module" <<'PY'
import sys
from pathlib import Path
path=Path(sys.argv[1]); module=sys.argv[2]; original=path.read_text()
old='(Dynamic.edit · (Dynamic.setSearchPath c.forceRpath new) c.pageSize c.keepOld)'
new=f'(fun input => Dynamic.edit (if c.keepOld then input else ({module}.prepare input).toOption.getD input)\n            (Dynamic.setSearchPath c.forceRpath new) c.pageSize c.keepOld)'
assert original.count(old)==1
path.write_text(f'import Editor.{module}\n'+original.replace(old,new))
PY
  (cd "$d/editor" && lake build patchelf)
  if test "$module" = RelativePrefix; then name=relr; else name=keep; fi
  cp "$d/editor/.lake/build/bin/patchelf" "$d/$name-native"
done
python3 -Bu "$packet/replay.py"
