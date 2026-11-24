"""GNU ELF64 little-endian glibc: replay.py UPSTREAM SELECTED CANDIDATE_EDITOR [NIX_SCANNER ZLIB_STORE]."""
from pathlib import Path
import os
import hashlib
import runpy
import shutil
import struct
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
inventory = runpy.run_path(str(here.parent.parent/'replay.py'))
root, name, long = (inventory[k] for k in ('ROOT', 'NAME', 'LONG'))
reference, selected, editor = (Path(a).resolve() for a in sys.argv[1:4])
candidate = editor/'.lake/build/bin/patchelf'
env = {k:v for k,v in os.environ.items() if k not in ('LEAN_PATH','LD_LIBRARY_PATH','LD_PRELOAD','PATCHELF_DEBUG')}
env['LC_ALL'] = 'C'


def run(*argv, cwd=None):
    return subprocess.check_output(argv, cwd=cwd, env=env)


def digest(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()


def inventory_cases(work):
    src = work/'stock.so'
    shutil.copy(root/'tests/shared-rpath.c', work)
    run('gcc', f'-fdebug-prefix-map={work}=/tmp/patchelf-final-options.YWDr6j6L/src/tests',
        '-fpic','-g','-O2','-c','shared-rpath.c','-o','obj.o', cwd=work)
    run('gcc','-shared','-Wl,--disable-new-dtags,-rpath=a_symbol_name','-o',src,'obj.o', cwd=work)
    watch = work/'watch'
    run('cc',here.parent/'watch.c','-o',watch,'-ldl')
    pos, _, va, _, owner = inventory['pool'](src)
    original = src.read_bytes()
    sections = inventory['sections'](original)[2]
    origin = name+b'\0'
    for width in (0,4,14):
        data = bytearray(original)
        if width:
            for sym in (s for s in sections if s[1] in (2,11)):
                pool = sections[sym[6]]
                names = data[pool[4]:pool[4]+pool[5]]
                for record in range(sym[4],sym[4]+sym[5],sym[9]):
                    index, = struct.unpack_from('<I',data,record)
                    if names[index:names.index(0,index)] == name:
                        struct.pack_into('<HQQ',data,record+6,owner,va,width)
        before = work/'before.so'
        before.write_bytes(data)
        for label,tool in [('upstream',reference),('selected',selected),('candidate',candidate)]:
            for keep in (False,True):
                flags = ['--no-clobber-old-sections'] if keep else []
                counts, hashes = [], []
                for output,source,path in [('long',before,long),('short',before,'shrt_rpth'),
                                           ('longer',work/'long',long+'__even_larger')]:
                    out = work/output
                    run(tool,*flags,'--set-rpath',path,'--output',out,source)
                    checked = work/'printed'
                    stdout = run(tool,*flags,'--print-rpath','--set-rpath',path,'--output',checked,source)
                    assert stdout == run(reference,'--print-rpath',source) and checked.read_bytes() == out.read_bytes()
                    assert run(reference,'--print-rpath',out) == run(candidate,'--print-rpath',out) == path.encode()+b'\n'
                    assert name in run('nm','-D',out)
                    hashes.append(digest(out))
                    strings = run('strings',out).splitlines()
                    counts.append(tuple(sum(x in row for row in strings) for x in (name,b'XXXXXXXX')))
                    if keep or tool == selected: expected = origin
                    elif tool == reference: expected = b'Z'*14
                    else: expected = origin[:width]+bytes(14-width)
                    assert out.read_bytes()[pos:pos+14] == expected
                    if width:
                        obj, result = run(sys.executable,'-c',inventory['READ'],out,'object','14').split()
                        assert obj.decode() == expected.hex() and int(result) == int.from_bytes(expected[:4],'little')
                    else:
                        assert run(watch,out,str(va)).split() == [b'73',expected.hex().encode()]
                n = 3 + int(keep or tool == selected or (width == 14 and tool == candidate))
                extra = int(keep and tool == reference)
                assert counts == [(n,0),(n,0),(n+extra,1+extra)]
                print(width or 'stock',label,'keep' if keep else 'bare',counts,hex(pos),hex(va),expected.hex(),digest(before),*hashes)


def fallback_cases(work):
    source = work/'padded.c'
    source.write_text('__asm__(".text\\n.space 8192,0\\n"); int a_symbol_name; int foo(void){return a_symbol_name;}')
    linked = work/'padded.so'
    run('gcc','-fPIC','-shared','-O2','-Wl,--disable-new-dtags,-rpath=a_symbol_name',source,'-o',linked)
    original = linked.read_bytes()
    phoff, = struct.unpack_from('<Q',original,32)
    guest = 'import ctypes,sys;print(ctypes.CDLL(sys.argv[1]).foo())'
    for shadow in (False,True):
        data = bytearray(original)
        va = 8192-4095
        offset = va + (2*65536 if shadow else 0)
        data[phoff+112:phoff+336] = original[phoff+56:phoff+280]
        struct.pack_into('<II6Q',data,phoff+56,1,5,offset,va,va,1,1,65536)
        start = offset//4096*4096
        data.extend(bytes(max(0,start+4096-len(data))))
        if shadow: data[start:start+4096] = original[4096:8192]
        before,mid,out = (work/name for name in ['before.so','mid.so','final.so'])
        before.write_bytes(data)
        path = 'z'*55
        for tool,result in [(selected,mid),(candidate,out)]:
            run(tool,'--set-rpath',path,'--output',result,before)
            assert run(tool,'--print-rpath',result) == path.encode()+b'\n'
        assert all(run(sys.executable,'-c',guest,f) == b'0\n' for f in (before,mid,out))
        result = run('lake','-d','proofs','env','lean','--run',here/'Stage.lean',before,mid,out,path,cwd=editor)
        assert (out.read_bytes() == mid.read_bytes()) == shadow
        assert (b'uninspected pool placement readers; candidate=false; fallback=true' if shadow
                else b'; read; candidate=true; fallback=false') in result
        print(result.decode().strip(),*(digest(f) for f in (before,mid,out)))


with tempfile.TemporaryDirectory(prefix='patchelf-retired-extents-') as dirname:
    work = Path(dirname)
    inventory_cases(work)
    fallback_cases(work)
    if len(sys.argv) == 6:
        scanner,store = (Path(x).resolve() for x in sys.argv[4:])
        sys.argv = [sys.argv[0],str(reference),str(candidate)]
        check = runpy.run_path(str(here.parent/'replay.py'))['nix']
        os.chdir(work)
        check(work,scanner,store)
