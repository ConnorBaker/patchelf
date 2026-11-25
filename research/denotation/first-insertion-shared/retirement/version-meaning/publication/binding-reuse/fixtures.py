"""Construct the same linked LLD, alternate version and reordered-operation packages."""
from pathlib import Path
import runpy
import shutil
import struct
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[6]
v = runpy.run_path(str(HERE.parents[1]/'replay.py'))
h, run, sha = v['h'], v['run'], v['sha']


def files(work, callback):
    h['sources'](work)
    sub = Path('scratch/verdef-relocate')
    maps = work/sub/'vexe.map'
    maps.write_text(maps.read_text().replace('MYAPP_1.0','MYC0P_1.0'))
    run('cc','-O0','-no-pie','-fno-pie','-fuse-ld=lld','-rdynamic','-Wl,--version-script='+str(sub/'vexe.map'),
        '-o',sub/'vexe-lld',sub/'vexe.c',cwd=work)
    shutil.copy2(work/sub/'vexe-lld',work/'collision')
    v['compile_twins'](work)
    src = work/'vexe-lld'
    for name in ('elf.h','patchelf.h','patchelf.cc'):
        (work/name).write_bytes(run('git','-C',ROOT,'show',h['SHA']+':src/'+name).stdout)
    run('c++','-std=c++17','-O1','patchelf.cc','-o','upstream',cwd=work)
    for name,binary in [('upstream-edited',work/'upstream'),('callback-edited',callback)]:
        out = work/name
        shutil.copy2(src,out)
        run(binary,'--set-rpath',h['REQUEST'],out)
    (work/'map').write_text('exported_api portable_package_api\n')
    options = {'rename':['--rename-dynamic-symbols',str(work/'map')], 'path':['--set-rpath',h['REQUEST']]}
    for name,ops in [('renamed-original',['rename']),('renamed-callback',['rename','path']),('callback-before-rename',['path','rename'])]:
        out = work/name
        shutil.copy2(src,out)
        for op in ops: run(callback,*options[op],out)
    table = h['directory'](src.read_bytes())
    dyn, = [p for _,p in table[2] if p[0]==2]
    for name,tag,replacement in [('missing-verdef',0x6ffffffc,0x6ffffdf0),('duplicate-versym',0x6ffffffc,0x6ffffff0)]:
        data = bytearray(src.read_bytes())
        i, = [pos for pos in range(dyn[2],dyn[2]+dyn[5],16) if struct.unpack_from('<Q',data,pos)[0]==tag]
        struct.pack_into('<Q',data,i,replacement)
        (work/name).write_bytes(data)
    for name,old in [('missing-dynamic',2),('duplicate-dynamic',0x6474e551)]:
        data = bytearray(src.read_bytes())
        off,i = table[0],next(i for i,p in table[2] if p[0]==old)
        struct.pack_into('<I',data,off+56*i,0 if old==2 else 2)
        (work/name).write_bytes(data)
    data = bytearray((work/'version-one').read_bytes())
    section, = [s for _,s in h['directory'](data)[3] if s[1]==0x6ffffffd]
    at = section[4]
    for index in (1,2,3):
        assert struct.unpack_from('<H',data,at+4)[0] == index
        if index == 3:
            struct.pack_into('<HH',data,at+2,0,2)
        else:
            at += struct.unpack_from('<I',data,at+16)[0]
    (work/'duplicate-definition').write_bytes(data)
    (work/'both.c').write_text((work/'vexe.c').read_text()+'\nint another_export(void) { return 17; }\n')
    (work/'both.map').write_text('MYAPP_1.0 {global: exported_api; another_export; local: *;};\n')
    run('cc','-O0','-no-pie','-fno-pie','-fuse-ld=lld','-rdynamic','-Wl,--version-script=both.map',
        '-o','two-exports','both.c',cwd=work)
    (work/'variant.c').write_text((work/'vexe.c').read_text().replace(
        'int exported_api(void)', '__attribute__((aarch64_vector_pcs)) int exported_api(void)'))
    run('cc','-O0','-no-pie','-fno-pie','-fuse-ld=lld','-rdynamic','-Wl,--version-script=vexe.map',
        '-o',sub/'vexe-lld','variant.c',cwd=work)
    shutil.copy2(work/sub/'vexe-lld',work/'variant-pcs')
    variant=run('readelf','-Ws',work/'variant-pcs').stdout
    assert any(b'GLOBAL DEFAULT [VARIANT_PCS]' in row and b'exported_api@@MYAPP_1.0' in row for row in variant.splitlines())
    # The file can retain its loadable program table even after all section metadata is withdrawn.
    data = bytearray(src.read_bytes())
    struct.pack_into('<Q',data,40,0)
    data[58:64]=bytes(6)
    (work/'no-sections').write_bytes(data)
    (work/'no-sections').chmod(0o755)
    return ['vexe-lld','upstream-edited','callback-edited','version-one','version-two',
            'renamed-original','renamed-callback','callback-before-rename','missing-verdef','duplicate-versym','missing-dynamic',
            'duplicate-dynamic','duplicate-definition','two-exports','no-sections','collision','variant-pcs']


def convention(work):
    source,alternate = (p.read_bytes() for p in (work/'vexe-lld',work/'variant-pcs'))
    def view(data):
        table = dict(h['directory'](data)[3])
        symbols, = [s for s in table.values() if s[1]==11]
        strings = table[symbols[6]]
        def contents(s): return data[s[4]:s[4]+s[5]]
        pool = contents(strings)
        pairs = [(i,contents(symbols)[24*i:24*(i+1)]) for i in range(symbols[5]//24)]
        (i,row), = [(i,b) for i,b in pairs if pool[struct.unpack_from('<I',b)[0]:].split(b'\0',1)[0]==b'exported_api']
        equal = [contents(s) for s in table.values() if s[1] in (0x6ffffff6,0x6ffffffd,0x6fffffff)]+[pool]
        return i,row,equal
    i,first,tables=view(source)
    j,second,new=view(alternate)
    assert i==j and [k for k,(a,b) in enumerate(zip(first,second)) if a!=b]==[5] and tables==new
    assert (first[5],second[5])==(0,128)
    return dict(ordinal=i,st_value=struct.unpack_from('<Q',first,8)[0],original_other=first[5],variant_other=second[5])
