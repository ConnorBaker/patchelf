#!/bin/sh
# Build the actual binary consumer and use upstream to append ELF records beyond its payload.
set -eu
test "$#" -eq 2
src=$(CDPATH= cd -- "$(dirname "$0")" && pwd)
out=$1
ref=$2
mkdir -p "$out"
cc "$src/observe.c" -fPIE -pie -Wl,-soname,libtrace.so -Wl,-rpath,/old -o "$out/app"
python3 - "$out" <<'PY'
from pathlib import Path
import sys
h=Path(sys.argv[1]); app=h/'app'; (h/'offset').write_text(str(app.stat().st_size))
data=bytes((i*43+i//9+21)&255 for i in range(700)); (h/'payload').write_bytes(data)
with app.open('ab') as f: f.write(data)
PY
"$ref" --set-rpath "/lib/$(printf '%0200d' 0)" --output "$out/c-first" "$out/app"
chmod +x "$out/c-first"
"$out/c-first" "$(cat "$out/offset")"
