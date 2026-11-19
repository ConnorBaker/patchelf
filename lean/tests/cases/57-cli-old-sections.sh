#!/bin/sh
set -eu
tests=$(CDPATH= cd -- "$(dirname "$0")/.." && pwd)
: "${PATCHELF_BIN:=$tests/../.lake/build/bin/patchelf}"
bin=$(realpath "$PATCHELF_BIN")
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$work"
printf 'int value(void){return 99;}\n' > library.c
old=/nix/store/no-clobber-control/libshared.so
for mode in exclusive shared; do
    soname=libdistinct.so
    if [ "$mode" = shared ]; then soname=libshared.so; fi
    "${CC:-cc}" -fPIC -shared "-Wl,-rpath,$old,-soname,$soname" -o "$mode.so" library.c
done
python3 - "$bin" "$old" <<'PY'
import ctypes
import pathlib
import struct
import subprocess
import sys

bin, old = sys.argv[1:]
read = lambda name: pathlib.Path(name).read_bytes()
def image(blob):
    assert blob[:6] == b'\x7fELF\x02\x01', 'test requires little-endian ELF64'
    phoff, shoff = struct.unpack_from('<QQ', blob, 32)
    ehd, phsz, phnum, shsz, shnum, shnames = struct.unpack_from('<6H', blob, 52)
    rows = [struct.unpack_from('<IIQQQQIIQQ', blob, shoff+i*shsz) for i in range(shnum)]
    ns = rows[shnames]
    names = blob[ns[4]:ns[4]+ns[5]]
    sections = {names[r[0]:].split(b'\0',1)[0].decode():r for r in rows}
    dynamic,ds = sections['.dynamic'],sections['.dynstr']
    tags={}
    for tag,val in struct.iter_unpack('<qQ', blob[dynamic[4]:dynamic[4]+dynamic[5]]):
        if tag == 0: break
        tags[tag] = val
    active = [(0,ehd),(phoff,phoff+phsz*phnum),(shoff,shoff+shsz*shnum)]
    active.extend((r[4],r[4]+r[5]) for r in rows if r[1] not in (0,8))
    for i in range(phnum):
        kind,_,off,_,_,size,_,_ = struct.unpack_from('<II6Q',blob,phoff+phsz*i)
        if kind not in (0,1,0x6474e551,0x6474e552):
            active.append((off,off+size))
    return ds,tags,active,dynamic

new = '/relocated/' + 'p'*3000
for mode in ['shared','exclusive']:
    src = mode+'.so'
    original = read(src)
    ds,tags,_,_ = image(original)
    path = tags[29] if 29 in tags else tags[15]
    assert original[ds[4]+path:].startswith(old.encode()+b'\0')
    assert (tags[14] == path+len(old)-len('libshared.so')) == (mode == 'shared')
    for more in [[], ['--add-needed','lib'+'a'*6000+'.so']]:
        out = mode + ('-combined' if more else '-single')+'.so'
        subprocess.run([bin,'--no-clobber-old-sections','--set-rpath',new,*more,'--output',out,src],check=True)
        contents = read(out)
        after,_,active,_ = image(contents)
        assert after[4] != ds[4], 'fixture did not displace .dynstr'
        expected = bytearray(original[ds[4]:ds[4]+ds[5]])
        if mode == 'exclusive':
            expected[path:path+len(old)] = b'X'*len(old)
            assert old.encode() not in contents, 'obsolete path resurrected'
        else:
            assert subprocess.check_output([bin,'--print-soname',out]) == b'libshared.so\n'
        compared = 0
        for i, b in enumerate(expected,ds[4]):
            if all(i<lo or i>=hi for lo,hi in active):
                assert b == contents[i], (mode,more,hex(i),b,contents[i])
                compared += 1
        assert compared >= len(old), 'old-site check was vacuous'
        assert subprocess.check_output([bin,'--print-rpath',out]).decode().rstrip('\n') == new
        if more:
            first = read(mode + '-single.so')
            mid, _, _, _ = image(first)
            assert after[4] != mid[4], 'second stage did not displace the intermediate pool'
            seen = [i for i in range(mid[4], mid[4]+mid[5]) if all(i < lo or i >= hi for lo,hi in active)]
            assert len(seen) >= len(new), 'intermediate-site check was vacuous'
            assert all(contents[i] == first[i] for i in seen), 'lost the intermediate old site'
        else:
            assert ctypes.CDLL('./'+out).value() == 99

# Upstream moves the entire added set in one operation. Serializing individual
# additions changes the old DYNAMIC before the last one retires it.
src = 'exclusive.so'
args = [part for i in range(12) for part in ('--add-needed', f'libbatch{i}.so')]
subprocess.run([bin,'--no-clobber-old-sections',*args,'--output','batch.so',src],check=True)
a,b = read(src),read('batch.so')
*_, before = image(a)
_,_,active,after = image(b)
assert before[4] != after[4], 'batch did not move DYNAMIC'
seen = [i for i in range(before[4], before[4]+before[5]) if all(i < lo or i >= hi for lo,hi in active)]
assert len(seen) >= 16 and all(a[i] == b[i] for i in seen), 'batch retired intermediate DYNAMIC rows'
PY
