#!/bin/sh
set -eu
tests=$(CDPATH= cd -- "$(dirname "$0")/.." && pwd)
: "${PATCHELF_BIN:=$tests/../.lake/build/bin/patchelf}"
bin=$(realpath "$PATCHELF_BIN")
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$work"

printf 'int main(void) {return 0;}\n' > main.c
"${CC:-cc}" main.c -Wl,-rpath,/nix/store/aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa-old-only/lib -o input
python3 - <<'PY'
from pathlib import Path
# A nontext payload with a recognizable binary footer, representative of
# readers that locate application content relative to EOF.
payload = bytes(range(256)) * 257 + b'PACKAGER:/nix/store/aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa-old-only/lib\x00end of application data\xff'
Path('trailer').write_bytes(payload)
with Path('input').open('ab') as f:
    f.write(payload)
PY
cp input original
long="/lib/$(printf '%0200d' 0)"
"$bin" --no-clobber-old-sections --set-rpath "$long" --output flags input
cmp original input
"$bin" remove-rpath -o subcommand flags
"$bin" --remove-rpath --output noop subcommand
cmp subcommand noop
[ "$("$bin" --print-rpath flags)" = "$long" ]
[ -z "$("$bin" --print-rpath subcommand)" ]
./flags
chmod +x subcommand
./subcommand
python3 - <<'PY'
from pathlib import Path
payload = Path('trailer').read_bytes()
for file in ('input', 'flags', 'subcommand', 'noop'):
    data = Path(file).read_bytes()
    assert data.endswith(payload) and data.count(payload) == 1, file
    assert data.count(b'/nix/store/aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa-old-only/lib') == (2 if file == 'input' else 1), file
PY
