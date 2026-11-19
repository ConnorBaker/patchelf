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

def runtime_note(path, expected):
    subprocess.run([sys.executable,'-c',
        'import ctypes,sys; lib=ctypes.CDLL(sys.argv[1]); b=ctypes.create_string_buffer(121);'
        'assert lib.note_bytes(b)==1 and b.value==sys.argv[2].encode()',
        path, expected.decode()], check=True, env={**os.environ,'LD_LIBRARY_PATH':str(path.parent)})

def note_ordinal(data, name):
    ph,_,_,_=view(data)
    return next((i for i,(_,p) in enumerate(ph) if p[0]==4 and
                 data[p[2]+12:p[2]+12+len(name)]==name),None)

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
            runtime_note(out, marker if overlaps else b'')
            assert src.read_bytes()==b
        if overlaps:
            tool=os.environ['PATCHELF_BIN']
            soname='libretained-'+('q'*95)+'.so'
            subprocess.run([os.environ.get('CC','cc'),'-x','c','-fPIC','-shared','-','-o',root/soname],
                           input=b'int library(void){return 1;}',check=True)
            cached=root/'cached.so'
            subprocess.run([tool,'--build-resolution-cache','--output',cached,src],check=True)
            seed=bytearray(cached.read_bytes())
            ph,_,_,_=view(seed)
            obs_ix=note_ordinal(seed,b'OBS\0')
            cache_ix=note_ordinal(seed,b'NixOS\0')
            assert obs_ix is not None and cache_ix is not None
            # Place the retained NOTE after the removable cache NOTE. Dropping
            # and rebuilding the cache must transport this precise occurrence.
            if obs_ix<cache_ix:
                a,c=ph[obs_ix][0],ph[cache_ix][0]
                seed[a:a+56],seed[c:c+56]=seed[c:c+56],seed[a:a+56]
            for has_cache in (False, True):
                original=bytes(seed if has_cache else b)
                src.write_bytes(original)
                for extra in ([],['--set-rpath',marker.decode()],
                              ['--set-rpath',marker.decode(),'--build-resolution-cache']):
                    subprocess.run([tool,*extra,'--add-needed',soname,'--output',out,src],check=True)
                    result=out.read_bytes()
                    assert view(result)[1][4]!=view(original)[1][4]
                    assert observe(result)==(marker,marker)
                    assert (note_ordinal(result,b'NixOS\0') is not None)==('--build-resolution-cache' in extra)
                    if has_cache:
                        assert note_ordinal(result,b'OBS\0') < note_ordinal(original,b'OBS\0')
                    needed=subprocess.check_output([tool,'--print-needed',out]).splitlines()
                    assert needed[0]==soname.encode() and needed.count(soname.encode())==1
                    runtime_note(out,marker)
                    assert src.read_bytes()==original

                original_libs=subprocess.check_output([tool,'--print-needed',src]).splitlines()
                for verb,args in [('add-needed',[soname]),('replace-needed',[original_libs[0].decode(),soname]),
                                  ('remove-needed',[original_libs[0].decode()]),('set-soname',[soname]),
                                  ('set-rpath',['/replacement'])]:
                    subprocess.run([tool,verb,*args,'--output',out,src],check=True)
                    result=out.read_bytes()
                    path,desc=observe(result)
                    assert desc==marker and path==(b'/replacement' if verb=='set-rpath' else marker)
                    cache_present=note_ordinal(result,b'NixOS\0') is not None
                    assert cache_present==(has_cache and verb=='set-soname')
                    if has_cache and not cache_present:
                        assert note_ordinal(result,b'OBS\0') < note_ordinal(original,b'OBS\0')
                    names=subprocess.check_output([tool,'--print-needed',out]).splitlines()
                    if verb=='add-needed': assert sorted(names)==sorted(original_libs+[soname.encode()])
                    if verb=='remove-needed': assert original_libs[0] not in names
                    if verb=='replace-needed': assert original_libs[0] not in names and soname.encode() in names
                    if verb=='set-soname': assert subprocess.check_output([tool,'--print-soname',out]).strip()==soname.encode()
                    if verb in ('add-needed','set-rpath','set-soname'): runtime_note(out,marker)
                    assert src.read_bytes()==original

            # A file-only program reader crosses the string pool boundary into
            # the NEEDED row. Removing that row changes a retained byte even
            # though the complete pool stays at the same coordinates and bytes.
            stride,header_count=struct.unpack_from('<HH',b,58)
            shoff=struct.unpack_from('<Q',b,40)[0]
            sections=[struct.unpack_from('<IIQQQQIIQQ',b,shoff+i*stride) for i in range(header_count)]
            dyn=next(row for row in sections if row[1]==6)
            entry,name_offset=next((i,struct.unpack_from('<Q',b,i+8)[0])
                for i in range(dyn[4],dyn[4]+dyn[5],16) if struct.unpack_from('<Q',b,i)[0]==1)
            dependency=b[ds[4]+name_offset:].split(b'\0',1)[0].decode()
            pool_edge=ds[4]+ds[5]-1 if ds[4]<entry else ds[4]
            lo,hi=min(pool_edge,entry),max(pool_edge+1,entry+16)
            conflicting=bytearray(b)
            struct.pack_into('<II6Q',conflicting,slot,0x6ffaaeca,4,lo,2**55,2**55,hi-lo,hi-lo,1)
            src.write_bytes(conflicting)
            for extra in ([], ['--set-rpath',marker.decode()]):
                out.unlink(missing_ok=True)
                refused=subprocess.run([tool,*extra,'--remove-needed',dependency,'--output',out,src],
                                       capture_output=True)
                assert refused.returncode!=0 and b'conflicts with an emitted ELF field' in refused.stderr
                assert not out.exists() and src.read_bytes()==conflicting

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
        # An unrelated header splice leaves the source declaration and every
        # selected byte unchanged, even when the LOAD mapping is ambiguous.
        abi,code=('Linux',3) if bad[7]!=3 else ('FreeBSD',9)
        subprocess.run([os.environ['PATCHELF_BIN'],'--set-os-abi',abi,'--set-rpath',marker.decode(),
                        '--output',out,src],check=True)
        expected=bad.copy()
        expected[7]=code
        assert out.read_bytes()==expected
        subprocess.run([os.environ['PATCHELF_BIN'],'--build-resolution-cache','--set-rpath',marker.decode(),
                        '--output',out,src],check=True)
        assert note_ordinal(out.read_bytes(),b'NixOS\0') is not None
        for args in (['--add-needed','lib-extra-required.so'],['--set-rpath','/different']):
            out.unlink(missing_ok=True)
            changed=subprocess.run([os.environ['PATCHELF_BIN'],*args,'--output',out,src],capture_output=True)
            assert changed.returncode!=0 and b'ambiguous LOAD mapping' in changed.stderr
            assert not out.exists() and src.read_bytes()==bad

PY
