#!/bin/sh -eu
# Legacy subcommands must not leave stale persistent loader notes behind.
cd "$(dirname "$0")/.."
: "${PATCHELF_BIN:=$(pwd)/../.lake/build/bin/patchelf}"
export PATCHELF_BIN
python3 - <<'PY'
import os,pathlib,struct,subprocess,tempfile
binary=os.path.abspath(os.environ['PATCHELF_BIN'])
def run(args):
    p=subprocess.run([binary,*map(str,args)],capture_output=True)
    assert p.returncode==0,(args,p.returncode,p.stderr)
    return p.stdout

def note(data):
    h=struct.unpack_from('<16sHHIQQQIHHHHHH',data)
    sh=[struct.unpack_from('<IIQQQQIIQQ',data,h[6]+64*i) for i in range(h[12])]
    names=data[sh[h[13]][4]:sh[h[13]][4]+sh[h[13]][5]]
    return next((s for s in sh if names[s[0]:].split(b'\0',1)[0]==b'.note.nixos.ldcache'),None)

with tempfile.TemporaryDirectory(prefix='patchelf-legacy-cache-') as work:
    root=pathlib.Path(work);source=root/'source'
    p=subprocess.run([os.environ.get('CC','cc'),'-x','c','-','-o',source,'-Wl,-rpath,$ORIGIN'],
        input=b'#include <stdio.h>\nint main(void){return puts("legacy-ok") < 0;}\n',capture_output=True)
    assert p.returncode==0,p.stderr
    if source.read_bytes()[:6]!=b'\x7fELF\2\1':raise SystemExit(77)
    dependency=run(['--print-needed',source]).splitlines()[0].decode()
    cached=root/'cached';run(['--build-resolution-cache','--output',cached,source])
    original=cached.read_bytes();cache=note(original);assert cache
    cases=[(['set-rpath','$ORIGIN'],True),(['set-rpath','--force-rpath','$ORIGIN'],True),
        (['set-rpath','relative'],False),(['add-rpath','relative'],False),
        (['remove-rpath'],False),(['shrink-rpath'],True),
        (['remove-needed','absent.so'],True),(['remove-needed',dependency],False),
        (['replace-needed','absent.so','another.so'],True),
        (['replace-needed',dependency,'another.so'],False),(['add-needed','another.so'],False)]
    for i,(args,kept) in enumerate(cases):
        output=root/f'output-{i}'
        run([*args,'--output',output,cached])
        data=output.read_bytes()
        assert bool(note(data))==kept,(args,'cache presence')
        if not kept:
            assert data[cache[4]:cache[4]+cache[5]]==b'\0'*cache[5],(args,'cache scrub')
        assert cached.read_bytes()==original
    print(f'PASS: {len(cases)} legacy CLI cache invalidation controls')
PY
