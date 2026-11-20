#!/bin/sh -eu
# Real versioned providers with non-interleaved Verneed/Vernaux records.
cd "$(dirname "$0")/.."
: "${PATCHELF_BIN:=$(pwd)/../.lake/build/bin/patchelf}"
export PATCHELF_BIN
case $(uname -sm) in 'Linux aarch64'|'Linux x86_64') ;; *) exit 77 ;; esac
command -v "${CC:-cc}" >/dev/null && command -v python3 >/dev/null || exit 77
python3 - <<'PY'
import os, pathlib, struct, subprocess, tempfile
P=pathlib.Path
cc=os.getenv('CC','cc'); tool=os.environ['PATCHELF_BIN']
def run(*args): return subprocess.check_output(list(map(str,args)),stderr=subprocess.STDOUT)
def section(b):
    assert b[:6]==b'\x7fELF\2\1'
    off=struct.unpack_from('<Q',b,40)[0]; stride,count=struct.unpack_from('<HH',b,58)
    found=[struct.unpack_from('<QQ',b,off+i*stride+24) for i in range(count)
           if struct.unpack_from('<I',b,off+i*stride+4)[0]==0x6ffffffe]
    assert len(found)==1
    return found[0]
def observe(path):
    # Use a subprocess so unloading/cache behavior cannot mask a bad edit.
    return run('python3','-c','import ctypes,sys; s=ctypes.CDLL(sys.argv[1]); assert s.answer()==42',path)
with tempfile.TemporaryDirectory() as temp:
    d=P(temp)
    for name,value in [('left',17),('right',25)]:
        (d/(name+'.c')).write_text(f'int {name}(void) {{ return {value}; }}')
        (d/(name+'.map')).write_text(f'VERSION_{name} {{ global: {name}; local: *; }};')
        run(cc,'-shared','-fPIC','-nostdlib',f'-Wl,-soname,lib{name}.so',
            '-Wl,--version-script='+str(d/(name+'.map')),d/(name+'.c'),'-o',d/f'lib{name}.so')
    (d/'main.c').write_text('extern int left(void),right(void); int answer(void){return left()+right();}')
    original=d/'original.so'
    run(cc,'-shared','-fPIC','-nostdlib',d/'main.c','-L'+str(d),'-lleft','-lright',
        '-Wl,-rpath,$ORIGIN:/obsolete-version-layout-path','-o',original)
    raw=bytearray(original.read_bytes()); off,size=section(raw)
    records=[]; pos=0
    while True:
        h=list(struct.unpack_from('<HHIII',raw,off+pos)); assert h[1]==1
        a=bytes(raw[off+pos+h[3]:off+pos+h[3]+16]); records.append((h,a))
        if h[4]==0: break
        pos+=h[4]
    assert len(records)==2 and size==64
    for i,(h,a) in enumerate(records):
        h[3]=32; h[4]=16 if i==0 else 0
        struct.pack_into('<HHIII',raw,off+i*16,*h)
        raw[off+32+i*16:off+48+i*16]=a
    grouped=d/'grouped.so'; grouped.write_bytes(raw); observe(grouped)
    before=bytes(raw[off:off+size])
    for mode,request in [('fit','$ORIGIN'),('grow','$ORIGIN:/'+('long-version-path/'*12))]:
        out=d/(mode+'.so'); run(tool,'--set-rpath',request,'--output',out,grouped)
        b=out.read_bytes(); no,ns=section(b)
        assert ns==size and b[no:no+ns]==before, 'unrelated version-need records changed'
        observe(out)
    # Changed provider names must still retain the correct auxiliary version.
    renamed=d/'renamed.so'; (d/'libleft-renamed.so').symlink_to(d/'libleft.so')
    run(tool,'--replace-needed','libleft.so','libleft-renamed.so','--output',renamed,grouped)
    observe(renamed)
    assert grouped.read_bytes()==raw
    print('PASS: grouped version chain, fitting/growing RUNPATH and renamed provider')
PY
