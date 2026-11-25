"""Compare the same package request with an independently materialized zero-fill region."""
from hashlib import sha256
import json
import os
import platform
from pathlib import Path
import runpy
import struct
import subprocess
import sys
import tempfile

REPO = next(p for p in Path(__file__).resolve().parents if (p / 'editor/tests/program_headers.py').exists())
TEST = runpy.run_path(str(REPO / 'editor/tests/program_headers.py'))
EDITOR = Path(sys.argv[1]).resolve()
OLD, NEW = 'libfirst.so.1', 'libreplacement-long-name.so.19'
PATH = '$ORIGIN/../lib' + ':/unused/pht' * 350
BACKING = '''
    for (int i = 0; i < h.e_phnum; i++) {
        ElfW(Phdr) p = on_disk[i];
        uintptr_t va = (uintptr_t)zero - info->dlpi_addr;
        if (p.p_type == PT_LOAD && p.p_vaddr <= va && va + sizeof zero <= p.p_vaddr + p.p_memsz) {
            unsigned long n = va >= p.p_vaddr+p.p_filesz ? 0 : p.p_vaddr+p.p_filesz-va;
            printf("%lu %lu\\n", (unsigned long)va, n > sizeof zero ? (unsigned long)sizeof zero : n);
            return 1;
        }
    }
    return -1;'''


def back(file, target, va, corrupt=False):
    b = bytearray(file.read_bytes())
    phoff, rows = TEST['headers'](file)
    i, p = next((i,p) for i,p in enumerate(rows) if p[0] == 1 and p[3] <= va < p[3]+p[6])
    lo, hi = p[2]+p[5], p[2]+p[6]
    overlap = lambda s,n: n > 0 and s < hi and lo < s+n
    assert not overlap(phoff, 56*len(rows)) and all(not overlap(r[2], r[5]) for r in rows)
    shoff, = struct.unpack_from('<Q', b, 40)
    stride, count = struct.unpack_from('<HH', b, 58)
    assert stride == 64 and lo < hi
    sht = bytearray(b[shoff:shoff+stride*count])
    original = bytes(b)
    b.extend(bytes(max(hi-len(b), 0)))
    b[lo:hi] = bytes(hi-lo)
    if corrupt:
        b[p[2]+va-p[3]] = 1
    for j in range(count):
        _, kind, flags, _, off, size, _, _, align, _ = struct.unpack_from('<IIQQQQIIQQ', sht, j*stride)
        if kind != 8 and overlap(off,size):
            assert flags & 2 == 0
            b.extend(bytes(-len(b) % max(1,align)))
            struct.pack_into('<Q', sht, j*stride+24, len(b))
            b.extend(original[off:off+size])
    b.extend(bytes(-len(b) % 8))
    struct.pack_into('<Q', b, 40, len(b))
    struct.pack_into('<Q', b, phoff+i*56+32, p[6])
    b.extend(sht)
    for j in range(count):
        base = j*stride
        kind, = struct.unpack_from('<I',sht,base+4)
        new, size = struct.unpack_from('<QQ',sht,base+24)
        old, = struct.unpack_from('<Q',original,shoff+base+24)
        assert kind == 8 or b[new:new+size] == original[old:old+size]
    target.write_bytes(b)
    target.chmod(0o755)


def slide_file_page(file, target):
    # Keep the additional LOAD's virtual addresses and its complete payload.
    original = file.read_bytes()
    phoff, rows = TEST['headers'](file)
    fresh, = [r for r in rows if r[0] == 1 and r[2] <= phoff < r[2]+r[5]]
    cut = fresh[2]
    assert cut > 0 and all(r[2]+r[5] <= cut or r[2] >= cut for r in rows)
    sh, = struct.unpack_from('<Q', original, 40)
    stride, count = struct.unpack_from('<HH', original, 58)
    assert sh+stride*count <= cut and all(r[7] <= 65536 for r in rows if r[0] == 1)
    shift = 65536
    b = bytearray(original[:cut] + bytes(shift) + original[cut:])
    struct.pack_into('<Q', b, 32, phoff+shift)
    for i,r in enumerate(rows):
        if r[2] >= cut:
            struct.pack_into('<Q', b, phoff+shift+56*i+8, r[2]+shift)
    for i in range(count):
        field = sh+stride*i+24
        offset, = struct.unpack_from('<Q', b, field)
        if offset >= cut:
            struct.pack_into('<Q', b, field, offset+shift)
    target.write_bytes(b)
    target.chmod(0o755)


def observe(file, expect, backed):
    proc = subprocess.run([file], capture_output=True, env={'LC_ALL':'C'})
    assert proc.returncode == expect, (proc.returncode, proc.stdout, proc.stderr)
    va, n = map(int, proc.stdout.split())
    assert n == backed
    phoff, rows = TEST['headers'](file)
    elected = [r for r in rows if r[0]==6]
    owner, = [r for r in rows if r[0]==1 and r[2] <= phoff and phoff+56*len(rows) <= r[2]+r[5]]
    assert elected[0][3] == owner[3]+phoff-owner[2]
    bss, = [r for r in rows if r[0]==1 and r[3] <= va < r[3]+r[6]]
    dyn, = [r for r in rows if r[0] == 2]
    data = file.read_bytes()
    words = dict(struct.iter_unpack('<QQ',data[dyn[2]:dyn[2]+dyn[5]]))
    strva, strlen = words[5], words[10]
    pool, = [r for r in rows if r[0]==1 and r[3] <= strva and strva+strlen <= r[3]+r[5]]
    return dict(pool_offset_va_len=[pool[2]+strva-pool[3],strva,strlen],bytes=file.stat().st_size, sha256=sha256(file.read_bytes()).hexdigest(), ret=expect,
                zero_va=va, file_backed_zero_bytes=n, phnum=len(rows), phoff=phoff, phdr_va=elected[0][3],
                load_offset_va_filesz_memsz=bss[2:4]+bss[5:7])


with tempfile.TemporaryDirectory(prefix='patchelf-placement-observers-') as tmp:
    root = Path(tmp)
    bin, lib = root/'bin', root/'lib'
    bin.mkdir(); lib.mkdir()
    def build(args, source):
        subprocess.run(['cc','-fuse-ld=bfd','-x','c','-','-x','none',*args],input=source,text=True,check=True)
    for name, ret in [(OLD,17),(NEW,29)]:
        build(['-shared','-fPIC','-Wl,-soname,'+name,'-o',lib/name], 'int package_value(void) {return %d;}' % ret)
    guest = '#include <stdio.h>\n' + TEST['GUEST'].replace('#define _GNU_SOURCE', '').replace('    return 1;',BACKING)
    src, out = bin/'original', bin/'changed'
    build(['-D_GNU_SOURCE','-fPIE','-pie','-Wl,-rpath,'+PATH,'-L'+str(lib),'-l:'+OLD,'-o',src],guest)
    def edit(source, target):
        subprocess.run([EDITOR,'--replace-needed',OLD,NEW,'--output',target,source],check=True)
    edit(src,out)
    result = {n:observe(f,ret,0) for n,f,ret in [('original',src,17),('public',out,29)]}
    for label,file,ret in [('original',src,17),('public',out,29)]:
        for bad in (False, True):
            case=label+('-changed-byte' if bad else '-explicit-zeros')
            target=bin/case
            back(file,target,result[label]['zero_va'],bad)
            result[case]=observe(target,102 if bad else ret,24576)
    alternate=bin/'nonaffine'
    slide_file_page(out,alternate)
    result['public-shifted-file-load']=observe(alternate,29,0)
    assert result['public-shifted-file-load']['phoff'] == result['public']['phoff']+65536
    assert result['public-shifted-file-load']['phdr_va'] == result['public']['phdr_va']
    shown = lambda exe: subprocess.check_output([EDITOR,'--print-needed',exe]).decode().splitlines()
    assert shown(out) == shown(alternate) and NEW in shown(out) and OLD not in shown(out)
    # The path and its complete payload remain readable if just PT_PHDR.p_memsz changes.
    wrong=bin/'wrong-phdr-size'
    bad=bytearray(alternate.read_bytes())
    off,rows=TEST['headers'](alternate)
    i,r=next((i,r) for i,r in enumerate(rows) if r[0]==6)
    struct.pack_into('<Q',bad,off+i*56+40,r[6]-1)
    wrong.write_bytes(bad)
    wrong.chmod(0o755)
    code=subprocess.run([wrong],env={'LC_ALL':'C'}).returncode
    assert code == 101 and shown(wrong)==shown(alternate)
    result['wrong-declared-phdr-size']={'ret':code,'length':r[6]-1,'actual':len(rows)*56,'needed':shown(wrong)}
    extra=bin/'explicit-first-then-edit'
    edit(bin/'original-explicit-zeros',extra)
    result['public-on-explicit-original']=observe(extra,29,24576)
    moved=root/'relocated'
    moved.mkdir()
    (lib/OLD).unlink()
    bin.rename(moved/'bin')
    lib.rename(moved/'lib')
    for name,backed in [('changed',0),('nonaffine',0),('public-explicit-zeros',24576),
                        ('explicit-first-then-edit',24576)]:
        assert observe(moved/'bin'/name,29,backed)['ret']==29
    ((moved/'lib')/NEW).unlink()
    for name in ['changed','nonaffine','public-explicit-zeros','explicit-first-then-edit']:
        missing=subprocess.run([moved/'bin'/name],capture_output=True,env={'LC_ALL':'C'})
        assert missing.returncode!=0 and NEW.encode() in missing.stderr
    print(json.dumps(dict(relocated={'old_withdrawn':29,'new_withdrawn':'missing '+NEW,'outputs':4},editor=sha256(EDITOR.read_bytes()).hexdigest(),host=platform.release(),machine=platform.machine(),
                          pagesize=os.sysconf('SC_PAGE_SIZE'),libc=os.confstr('CS_GNU_LIBC_VERSION'),old=OLD,new=NEW,cases=result),indent=2))
