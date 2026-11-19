#!/bin/sh -eu
: "${PATCHELF_BIN:=$(CDPATH= cd -- "$(dirname "$0")/../.." && pwd)/.lake/build/bin/patchelf}"
export PATCHELF_BIN
python3 - <<'PY'
import os
from pathlib import Path
import struct
import subprocess
import tempfile
import sys

def view(b):
    phoff, shoff = struct.unpack_from('<QQ', b, 32)
    phsz, phnum, shsz, shnum = struct.unpack_from('<4H', b, 54)
    ph = [(phoff+i*phsz,struct.unpack_from('<II6Q',b,phoff+i*phsz)) for i in range(phnum)]
    sh = [struct.unpack_from('<IIQQQQIIQQ',b,shoff+i*shsz) for i in range(shnum)]
    dyn = next(s for s in sh if s[1]==6)
    ds = sh[dyn[6]]
    at,idx = next((k,struct.unpack_from('<Q',b,k+8)[0]) for k in range(dyn[4],dyn[4]+dyn[5],16)
                  if struct.unpack_from('<Q',b,k)[0]==29)
    return ph,ds,at,idx

def observe(b):
    ph,ds,_,idx = view(b)
    n = next(p for _,p in ph if p[0]==4 and b[p[2]+12:p[2]+16]==b'OBS\0')
    a,z,kind = struct.unpack_from('<III',b,n[2])
    assert a==4 and kind==0x425354
    assert n[5]>=16+z
    desc=b[n[2]+16:n[2]+16+z]
    path=b[ds[4]+idx:].split(b'\0',1)[0]
    return path,desc

with tempfile.TemporaryDirectory() as d:
    root=Path(d)
    source=root/'built.so'
    marker=b'/nix/store/observed-path-0123456789'
    seed='p'*120
    reuse='libnew.so'
    subprocess.run([os.environ.get('CC','cc'),'-x','c','-fPIC','-shared','-',
                    '-Wl,-rpath,'+seed+',-soname,'+reuse,'-o',source],
                   input=br'''
#define _GNU_SOURCE
#include <link.h>
#include <stdint.h>
#include <string.h>

static int observe(struct dl_phdr_info *o, size_t ignored, void *result) {
    int mine=0;
    for (int i=0; i<o->dlpi_phnum; ++i) {
        const ElfW(Phdr) *p=o->dlpi_phdr+i;
        uintptr_t lo=o->dlpi_addr+p->p_vaddr, pc=(uintptr_t)&observe;
        if (p->p_type==PT_LOAD && pc>=lo && pc-lo<p->p_memsz) mine=1;
    }
    if (!mine) return 0;
    for (int i=0; i<o->dlpi_phnum; ++i) {
        const ElfW(Phdr) *p=o->dlpi_phdr+i;
        if (p->p_type!=PT_NOTE || p->p_filesz<16) continue;
        const char *s=(const char *)(o->dlpi_addr+p->p_vaddr);
        ElfW(Nhdr) n;
        memcpy(&n,s,sizeof n);
        if (n.n_namesz!=4 || n.n_type!=0x425354 || memcmp(s+12,"OBS",4)) continue;
        if (n.n_descsz>120 || n.n_descsz>p->p_filesz-16) return -1;
        memcpy(result,s+16,n.n_descsz);
        return 1;
    }
    return 0;
}
int note_bytes(char *dst) { return dl_iterate_phdr(observe,dst); }
''',check=True)
    orig=source.read_bytes()
    if orig[:6]!=b'\x7fELF\x02\x01': raise SystemExit(77)
    ph,ds,at,idx=view(orig)
    assert orig[ds[4]+idx:ds[4]+idx+len(seed)]==seed.encode()
    idx+=(-(ds[4]+idx))%4
    old=ds[4]+idx
    # Replace the GNU_EH_FRAME record with an additional PT_NOTE. It reads
    # straight from .dynstr and has no corresponding SHT_NOTE section.
    slot=next(k for k,p in ph if p[0]==0x6474e550)
    for overlaps in [False,True]:
        b=bytearray(orig)
        n=len(marker) if overlaps else 0
        note_size=16+((n+3)//4)*4
        struct.pack_into('<III4s',b,old,4,n,0x425354,b'OBS\0')
        b[old+16:old+17+len(marker)]=marker+b'\0'
        struct.pack_into('<Q',b,at+8,idx+16)
        va=ds[3]+idx
        struct.pack_into('<II6Q',b,slot,4,4,old,va,va,note_size,note_size,4)
        assert observe(b)==(marker,marker if overlaps else b'')
        src=root/'source.so'
        src.write_bytes(b)
        for verb,target,extra in [('--set-rpath',reuse,[]), ('--set-rpath','/new/value',[]),
                ('set-rpath','/new/'+'q'*550,[]), ('--set-rpath','/new/'+'q'*550,['--add-needed','libc.so.6']),
                ('--set-rpath','/new/'+'q'*550,['--no-clobber-old-sections','--add-needed','libc.so.6'])]:
            out=root/'patched.so'
            subprocess.run([os.environ['PATCHELF_BIN'],verb,target,*extra,'--output',out,src],check=True)
            data=out.read_bytes()
            assert observe(data)==(target.encode(),marker if overlaps else b''), (overlaps,target,observe(data))
            assert (marker+b'\0' in data)==overlaps, (overlaps,target)
            # Exercise the mapped lookup via the real loader, independently of
            # the file-offset observation above. A fresh process prevents reuse
            # of a previous case's dlopen handle.
            subprocess.run([sys.executable,'-c',
                'import ctypes,sys; lib=ctypes.CDLL(sys.argv[1]); b=ctypes.create_string_buffer(121);'
                'assert lib.note_bytes(b)==1 and b.value==sys.argv[2].encode()',
                out, marker.decode() if overlaps else ''], check=True)
            assert src.read_bytes()==b
        if overlaps:
            # The NOTE makes an in-place overwrite unsafe. Native patchelf's
            # string-reference walk sees an *unshared* RUNPATH, independently
            # of that NOTE, so a shorter request retains the distinct RPATH.
            dual=bytearray(b)
            shoff=struct.unpack_from('<Q',dual,40)[0]
            stride,count=struct.unpack_from('<HH',dual,58)
            sections=[struct.unpack_from('<IIQQQQIIQQ',dual,shoff+i*stride) for i in range(count)]
            dyn=next(row for row in sections if row[1]==6)
            rows=[(pos,*struct.unpack_from('<QQ',dual,pos)) for pos in range(dyn[4],dyn[4]+dyn[5],16)]
            soname=next(value for _,tag,value in rows if tag==14)
            end=next(pos for pos,tag,_ in rows if tag==0)
            assert end+32<=dyn[4]+dyn[5]
            struct.pack_into('<QQ',dual,end,15,soname)
            src.write_bytes(dual)
            subprocess.run([os.environ['PATCHELF_BIN'],'--set-rpath','/new','--output',out,src],check=True)
            data=out.read_bytes()
            assert observe(data)==(b'/new',marker)
            _,newds,runpos,_=view(data)
            runpos+=16
            while struct.unpack_from('<Q',data,runpos)[0] not in (0,15):
                runpos+=16
            tag,rp=struct.unpack_from('<QQ',data,runpos)
            assert tag==15 and data[newds[4]+rp:].split(b'\0',1)[0]==reuse.encode()


        # Keep the same file observer and give the NOTE a virtual address that
        # does not map its file offset. An identity request consumes no placement
        # resource. Asking for a copy must still return the exact input.
        bad=bytearray(b)
        struct.pack_into('<Q',bad,slot+16,va+1)
        src.write_bytes(bad)
        for verb in ('--set-rpath','set-rpath'):
            subprocess.run([os.environ['PATCHELF_BIN'],verb,marker.decode(),'--output',out,src],check=True)
            assert out.read_bytes()==bad
        changed=subprocess.run([os.environ['PATCHELF_BIN'],'--set-rpath','/different','--output',out,src],
                               capture_output=True)
        assert changed.returncode != 0 and b'ambiguous LOAD mapping' in changed.stderr
        assert out.read_bytes()==bad
PY
