#!/bin/sh
set -eu
tests=$(CDPATH= cd -- "$(dirname "$0")/.." && pwd)
: "${PATCHELF_BIN:=$tests/../.lake/build/bin/patchelf}"
[ -n "${PATCHELF_REFERENCE:-}" ] || exit 77
lean=$(realpath "$PATCHELF_BIN")
ref=$(realpath "$PATCHELF_REFERENCE")
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$work"
printf 'int main(void) { return 0; }\n' > main.c
"${CC:-cc}" main.c -Wl,-rpath,/old -o app
python3 - <<'PY'
from pathlib import Path
payload = bytes(range(256)) * 64 + b'application-footer\x00\xff'
Path('payload').write_bytes(payload)
with Path('app').open('ab') as f:
    f.write(payload)
PY
cp app initial
long="/lib/$(printf '%0200d' 0)"
"$ref" --set-rpath "$long" --output c-first app
cp c-first c-first-original
"$lean" --remove-rpath --output lean-second c-first
cmp c-first c-first-original
"$lean" --remove-rpath --output lean-third lean-second
cmp lean-second lean-third
"$lean" --set-rpath "$long" --output lean-first app
cp lean-first lean-first-original
"$ref" --set-rpath "$long/$long" --output c-second lean-first
cmp lean-first lean-first-original
cmp app initial
./lean-second
./c-second
python3 - <<'PY'
from pathlib import Path
from struct import unpack_from
payload = Path('payload').read_bytes()
data = {name: Path(name).read_bytes() for name in ('app','c-first','lean-second','lean-third','lean-first','c-second')}
for name, b in data.items():
    assert b.count(payload) == 1, name
# In the C output, new sections follow the payload. In this layout they
# leave its old position free, so a subsequent Lean edit can keep it there.
b = data['c-first']
shoff = unpack_from('<Q', b, 40)[0]
shnum = unpack_from('<H', b, 60)[0]
ends = [shoff + 64*shnum]
for i in range(shnum):
    _, kind, _, _, off, size = unpack_from('<IIQQQQ', b, shoff + i*64)
    if kind not in (0, 8) and size:
        ends.append(off + size)
assert b.index(payload) + len(payload) < max(ends)
assert b.index(payload) == data['lean-second'].index(payload)
assert data['lean-first'].endswith(payload)
PY
