"""Compare the on-disk resolution descriptor with the process's own PT_NOTE."""
import os
import platform
import re
import shutil
import struct

NOTES=r"""#define _GNU_SOURCE
#include <dlfcn.h>
#include <link.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
extern int package_version(void);
static int notes(struct dl_phdr_info *o, size_t size, void *arg) {
    if (strcmp(o->dlpi_name,(const char *)arg)) return 0;
    for (unsigned i = 0; i < o->dlpi_phnum; ++i) {
        const ElfW(Phdr) *ph = &o->dlpi_phdr[i];
        if (ph->p_type != PT_NOTE) continue;
        const unsigned char *p = (const void *)(o->dlpi_addr + ph->p_vaddr);
        size_t at = 0, end = ph->p_filesz, a = ph->p_align == 8 ? 8 : 4;
        while (end - at >= sizeof(ElfW(Nhdr))) {
            ElfW(Nhdr) h;
            memcpy(&h, p + at, sizeof h);
            size_t desc = at + ((sizeof h + (size_t)h.n_namesz + a-1) & ~(a-1));
            if (desc > end || h.n_descsz > end-desc) break;
            if (h.n_namesz == 6 && h.n_type == 0x63a86cb6 && !memcmp(p+at+sizeof h,"NixOS",6)) {
                printf("cache ");
                for (size_t j=0; j<h.n_descsz; ++j) printf("%02x",p[desc+j]);
                putchar('\n');
            }
            at = desc + (((size_t)h.n_descsz + a-1) & ~(a-1));
            if (at > end) break;
        }
    }
    return 1;
}
"""

MAIN=NOTES+r"""
int main(void) {
    dl_iterate_phdr(notes,"");
    printf("provider %d\n",package_version());
    return 0;
}
"""


def pool_symbol(file, sections):
    data = file.read_bytes()
    _, _, rows = sections(data)
    pool = next(r[6] for r in rows if r[1] == 6)  # SHT_DYNAMIC.sh_link
    tab = next(i for i, r in enumerate(rows) if r[1] == 2)
    _, _, _, _, pos, size, _, _, _, step = rows[tab]
    for i, at in enumerate(range(pos, pos + size, step)):
        _, info, _, owner, value, _ = struct.unpack_from('<IBBHQQ', data, at)
        if info % 16 == 3 and owner == pool:
            rel = next(r for r in rows if r[1] == 4 and not r[2] & 2 and r[6] == tab and r[5])
            return rows[pool][3], value, i, at+8, rel[4]+12
    raise AssertionError('missing static section symbol for the linked dynamic string table')


def check(reference, compact, work, run, sections):
    d=work/'resolution-note'
    d.mkdir()
    a,b=d/'first',d/'later'
    a.mkdir();b.mkdir()
    lib='libnote-reader.so.1'
    mapfile=d/'provider.map'
    mapfile.write_text('PKG_1 { global: package_version; local: *; };\n')
    suffix='reader.so.1'
    for dest,soname,value in ((a/lib,lib,31),(d/'waiting',lib,79),(a/suffix,suffix,53)):
        run(['cc','-fuse-ld=bfd','-fPIC','-shared','-nostdlib','-x','c','-',
             f'-Wl,-soname,{soname}',f'-Wl,--version-script={mapfile}','-o',dest],
            data=f'int package_version(void) {{ return {value}; }}')
    main=d/'main'
    run(['cc','-fuse-ld=bfd','-fPIE','-pie','-x','c','-','-x','none',a/lib,'-ldl',
         '-Wl,--emit-relocs',f'-Wl,-rpath,{a}:{b}','-o',main],data=MAIN)
    # The binary calls a versioned symbol. The host's ordinary loader chooses
    # between actual providers; independent application code reads the cache.
    assert 'PKG_1' in run(['readelf','-VW',main]).stdout
    def observe(file,desc,value,probe=None):
        rows=run(['readelf','-SW',file]).stdout
        named='.note.nixos.ldcache' in rows
        assert named==(desc is not None), (file,rows)
        r=run([probe,file] if probe else [file])
        want=[] if desc is None else ['cache '+desc.hex()]
        assert r.stdout.splitlines()==[*want,f'provider {value}'],(file,r.stdout)
        if desc is not None:
            m=re.search(r'\.note\.nixos\.ldcache\s+NOTE\s+\S+\s+([0-9a-fA-F]+)\s+([0-9a-fA-F]+)',rows)
            assert m
            off,size=(int(n,16) for n in m.groups())
            expected=struct.pack('<III6s2x',6,len(desc),0x63a86cb6,b'NixOS\0')+desc
            assert file.read_bytes()[off:off+size]==expected+bytes(-len(expected)%4)
    def descriptor(path,name=lib):
        return name.encode()+b'\0='+str(path/name).encode()+b'\0\0'
    if platform.machine() == 'aarch64':
        # With branch protection and no build ID, GNU ld emits only the
        # eight-aligned NOTE that also describes the GNU property.
        request=d/'property.so'
        run(['cc','-fuse-ld=bfd','-fPIC','-shared','-nostdlib','-mbranch-protection=standard',
             '-Wl,--build-id=none,-z,force-bti',f'-Wl,-rpath,{a}','-x','c','-','-x','none',a/lib,'-o',request],
            data='extern int package_version(void); int probe(void) { return package_version(); }')
        program=run(['readelf','-lW',request]).stdout.splitlines()
        assert [line.split()[-1] for line in program if line.lstrip().startswith('NOTE ')]==['0x8']
        probe=d/'property-client'
        run(['cc','-x','c','-','-ldl','-o',probe],data=NOTES+r"""
int main(int argc,char **argv) {
    void *h=dlopen(argv[1],RTLD_NOW);
    int (*value)(void)=h ? dlsym(h,"probe") : NULL;
    if (!value) return 1;
    dl_iterate_phdr(notes,argv[1]);
    printf("provider %d\n",value());
    return 0;
}
""")
        observe(request,None,31,probe)
        for tool in (reference,compact):
            out=d/'property-out.so'
            run([tool,'--build-resolution-cache','--output',out,request])
            observe(out,descriptor(a),31,probe)
        # The existing NOTE can grow on the original LOAD page while a package
        # reads its program-header count. The new named section changes e_shnum.
        from interpreter import address_of_object, symbol_bytes
        run(['cc','-fuse-ld=bfd','-fPIC','-shared','-nostdlib','-Wl,--build-id=sha1',
             f'-Wl,-rpath,{a}','-x','c','-','-x','none',a/lib,'-o',request],
            data='char header_byte; extern int package_version(void); int probe(void) { return package_version(); }')
        source=request.read_bytes()
        for offset in (56,60):
            request.write_bytes(address_of_object(source,b'header_byte',offset,sections))
            before=symbol_bytes(request,'header_byte',1)
            observe(request,None,31,probe)
            out.write_bytes(b'untouched')
            result=run([compact,'--build-resolution-cache','--output',out,request],ok=False)
            if offset==56:
                assert result.returncode==0 and not result.stdout
                assert symbol_bytes(out,'header_byte',1)==before
                observe(out,descriptor(a),31,probe)
            else:
                assert result.returncode==1 and 'cache metadata has another reader' in result.stderr
                assert out.read_bytes()==b'untouched'
    # Grow the pool across a cache edit. Comparing only SECTION symbol names
    # misses a stale st_value when its defining section retains the same index.
    empty = d / ('unused-' + 'x'*230)
    empty.mkdir()
    long_path = str(b) + ':' + str(empty)
    base, value, ordinal, sym_value, rel_symbol = pool_symbol(main, sections)
    assert base == value
    for ix,tool in enumerate((reference,compact)):
        file=d/f'subject-{ix}'
        shutil.copy2(main,file)
        observe(file,None,31)
        run([tool,'--build-resolution-cache',file])
        raw=file.read_bytes()
        observe(file,descriptor(a),31)
        # The kernel/guest still see the descriptor if the ELF no longer advertises an SHT.
        no_sht=bytearray(raw)
        struct.pack_into('<Q',no_sht,40,0)
        struct.pack_into('<HH',no_sht,60,0,0)
        control=d/'unlisted'
        control.write_bytes(no_sht)
        control.chmod(0o755)
        assert '.note.nixos.ldcache' not in run(['readelf','-SW',control]).stdout
        assert run([control]).stdout==run([file]).stdout
        sibling=d/'suffix-edit'
        shutil.copy2(file,sibling)
        run([tool,'--replace-needed',lib,suffix,sibling])
        assert f'File: {suffix} ' in run(['readelf','-VW',sibling]).stdout
        observe(sibling,None,53)
        assert b'='+str(a/lib).encode() not in sibling.read_bytes()
        run([tool,'--build-resolution-cache',sibling])
        observe(sibling,descriptor(a,suffix),53)
        run([tool,'--build-resolution-cache',file])
        assert file.read_bytes()==raw
        shutil.copy2(d/'waiting',b/lib)
        flagged=d/'flagged-cache'
        reply=run([tool,'--no-clobber-old-sections','--print-rpath','--set-rpath',str(b),
                   '--build-resolution-cache','--output',flagged,main])
        assert reply.stdout==f'{a}:{b}\n'
        observe(flagged,descriptor(b),79)
        os.utime(flagged,ns=(1000000000,1000000000))
        run([tool,'--no-clobber-old-sections','--build-resolution-cache',flagged])
        assert flagged.stat().st_mtime_ns==1000000000
        stale=run([tool,'--build-resolution-cache',file],ok=False)
        assert stale.returncode and stale.stderr and not stale.stdout
        assert file.read_bytes()==raw
        observe(file,descriptor(a),31)
        run([tool,'--set-rpath',long_path,file])
        new_base, new_value, *_ = pool_symbol(file, sections)
        assert new_base != base and new_value == new_base
        observe(file,None,79)
        assert b'='+str(a/lib).encode() not in file.read_bytes()
        run([tool,'--build-resolution-cache',file])
        observe(file,descriptor(b),79)
        (b/lib).unlink()

    # Keep an interior position relative to its own section. A static
    # relocation using the same role needs additional relocation semantics.
    for name, field, fmt, replacement in [('interior', sym_value, 'Q', base+2),
                                           ('referenced', rel_symbol, 'I', ordinal)]:
        changed = d/name
        data = bytearray(main.read_bytes())
        struct.pack_into('<'+fmt, data, field, replacement)
        changed.write_bytes(data)
        out = d/(name+'-edited')
        out.write_bytes(b'sentinel')
        result = run([compact, '--set-rpath', long_path, '--output', out, changed], ok=False)
        if name == 'interior':
            assert result.returncode == 0, result.stderr
            new_base, new_value, *_ = pool_symbol(out, sections)
            assert new_base != base and new_value == new_base+2
        else:
            assert result.returncode and out.read_bytes() == b'sentinel'
