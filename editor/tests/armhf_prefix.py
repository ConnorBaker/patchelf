"""Observe ordered ARMhf DYNAMIC rows and the provider chosen after relocating a package."""
import os
from pathlib import Path
import shutil
import struct
import subprocess

import path_formats


def table(file):
    raw = file.read_bytes()
    assert raw[:6] == b'\x7fELF\x01\x01' and struct.unpack_from('<H',raw,18)[0] == 40
    ph, sh = struct.unpack_from('<II', raw, 28)
    ps, pn, ss, sn = struct.unpack_from('<4H', raw, 42)
    programs = [struct.unpack_from('<8I',raw,ph+i*ps) for i in range(pn)]
    sections = [struct.unpack_from('<10I',raw,sh+i*ss) for i in range(sn)]
    p, = [p for p in programs if p[0]==2]
    s, = [s for s in sections if s[1]==6]

    def entries(pos,size):
        rows = list(struct.iter_unpack('<II',raw[pos:pos+size]))
        return rows[:next(i for i,row in enumerate(rows) if row[0]==0)]
    rows = entries(p[1],p[4])
    assert rows == entries(s[4],s[5])
    tags = dict(rows)
    va,n = tags[5],tags[10]
    owner, = [l for l in programs if l[0]==1 and l[2]<=va and va+n<=l[2]+min(l[4],l[5])]
    start = owner[1]+va-owner[2]
    pool = raw[start:start+n]
    linked = sections[s[6]]
    assert pool == raw[linked[4]:linked[4]+linked[5]]
    strings = [(t,pool[v:pool.index(0,v)].decode()) for t,v in rows if t in (1,14,15,29)]
    return rows,strings,p[1],p[4]//8


def check(reference, compact, work, run):
    where = work/'armhf-prefix'
    where.mkdir()
    original = Path(__file__).resolve().parents[2]/'tests/no-rpath-prebuild/no-rpath-armhf'
    rows,names,pos,_ = table(original)
    assert names == [(1,'libc.so.6')] and [v for t,v in rows if t==21] == [0]
    path = '/foo:/bar:/xxxxxxxxxxxxxxx'
    edited = where/'edited'
    for tool in [reference,compact]:
        host = run([tool,'--page-size','4096','--print-interpreter',tool]).stdout.rstrip('\n')
        run([tool,'--page-size','4096','--set-interpreter',host,'--set-rpath',path,'--output',edited,original])
        observed,strings,_,_ = table(edited)
        assert [t for t,_ in observed] == [29]+[t for t,_ in rows]
        assert strings == [(29,path),*names]
        assert run([tool,'--print-interpreter','--print-rpath',edited]).stdout == host+'\n'+path+'\n'

        # An existing DT_DEBUG is an identity, even when the stored number is nonzero.
        numeric = where/'numeric'
        raw = bytearray(original.read_bytes())
        index = next(i for i,row in enumerate(rows) if row[0]==21)
        struct.pack_into('<I',raw,pos+8*index+4,0x13579bdf)
        numeric.write_bytes(raw)
        run([tool,'--add-debug-tag','--output',edited,numeric])
        assert edited.read_bytes() == raw

    path_formats.check(compact, where, original, path, table, run, reference)

    asm = shutil.which('arm-linux-gnueabihf-as')
    ld = shutil.which('arm-linux-gnueabihf-ld.bfd')
    if not asm or not ld:
        print('ARMhf private-provider fixture skipped: install GNU ARMhf assembler and linker')
        return
    code = '.syntax unified\n.arm\n.fpu vfpv3\n.eabi_attribute 28,1\n.text\n'
    def assemble(name, label, instructions):
        source, obj = where/(name+'.s'), where/(name+'.o')
        source.write_text(code+f'.global {label}\n.type {label},%function\n{label}:\n'+instructions+'\n')
        run([asm,'-march=armv7-a','-mfpu=vfpv3','-mfloat-abi=hard','-o',obj,source])
        return obj

    app = assemble('app','_start',' bl package_value(PLT)\n mov r7,#1\n svc #0')
    provider = assemble('provider','package_value',' mov r0,#47\n bx lr')
    pkg = where/'package'
    lib = pkg/'lib'
    lib.mkdir(parents=True)
    bindir = pkg/'bin'
    bindir.mkdir()
    name = 'libcompact-armhf-provider.so'
    run([ld,'-shared','--spare-dynamic-tags=8','-soname',name,'-o',lib/name,provider])
    absent,soname,_,capacity = table(lib/name)
    assert capacity >= len(absent)+2 and all(t!=21 for t,_ in absent)
    run([ld,'-e','package_value','-o',where/'static',provider])
    source = bindir/'original'
    old, new = '/lib/ld-linux-armhf.so.9','/lib/ld-linux-armhf.so.3'
    request = '$ORIGIN/../lib'
    run([ld,'--dynamic-linker',old,'--spare-dynamic-tags=8','-e','_start','-o',source,app,lib/name])
    assert struct.unpack_from('<I',source.read_bytes(),36)[0] & 0x600 == 0x400  # ARM hard-float ABI
    oldrows,oldnames,_,_ = table(source)
    assert oldnames == [(1,name)]
    for label,tool in [('upstream',reference),('compact',compact)]:
        edited.write_bytes(b'previous output')
        miss = run([tool,'--add-debug-tag','--output',edited,where/'static'],ok=False)
        assert miss.returncode and edited.read_bytes()==b'previous output'
        run([tool,'--add-debug-tag','--output',edited,lib/name])
        got,strings,_,_ = table(edited)
        assert got[0] == (21,0) and [t for t,_ in got[1:]] == [t for t,_ in absent] and strings == soname
        out = bindir/label
        run([tool,'--page-size','4096','--set-interpreter',new,'--set-rpath',request,'--output',out,source])
        got,strings,_,_ = table(out)
        assert [t for t,_ in got] == [29]+[t for t,_ in oldrows] and strings == [(29,request),(1,name)]
        for suffix,args,tag in [('no-path',['--remove-rpath'],29),
                                ('no-needed',['--remove-needed',name],1)]:
            stripped = bindir/(label+'-'+suffix)
            run([tool,*args,'--output',stripped,out])
            after,kept,_,_ = table(stripped)
            assert [t for t,_ in after] == [t for t,_ in got if t!=tag]
            assert kept == [(t,v) for t,v in strings if t!=tag]

    qemu = os.environ.get('QEMU_ARM') or shutil.which('qemu-arm')
    loader = Path(os.environ.get('ARMHF_LOADER','/usr/arm-linux-gnueabihf/lib/ld-linux-armhf.so.3'))
    if not qemu or not loader.is_file():
        print('ARMhf guest execution skipped: set QEMU_ARM and ARMHF_LOADER to enable')
        return
    root = where/'guest'
    (root/'lib').mkdir(parents=True)
    shutil.copy2(loader,root/new[1:])
    (root/old[1:]).symlink_to(Path(new).name)
    pkg = pkg.rename(where/'installed')
    def launch(file, donor=False, preload=False):
        args = [qemu,'-L',root]
        if donor:
            args += ['-E',f'LD_LIBRARY_PATH={pkg}/lib']
        if preload:
            args += ['-E',f'LD_PRELOAD={pkg}/lib/{name}']
        return subprocess.run([*args,pkg/'bin'/file],cwd=work,env={'LC_ALL':'C'},capture_output=True)
    assert launch('original',donor=True).returncode==47
    missing = launch('original')
    assert missing.returncode==127 and name.encode() in missing.stderr
    (root/old[1:]).unlink()
    missing = launch('original',donor=True)
    assert missing.returncode and old.encode() in missing.stderr
    for label in ['upstream','compact']:
        assert launch(label).returncode==47
        no_path = label+'-no-path'
        missing = launch(no_path)
        assert missing.returncode==127 and name.encode() in missing.stderr
        assert launch(no_path,donor=True).returncode==47
        no_needed = label+'-no-needed'
        unresolved = launch(no_needed,donor=True)
        assert unresolved.returncode==127 and b'undefined symbol: package_value' in unresolved.stderr, unresolved
        assert launch(no_needed,preload=True).returncode==47
    (pkg/'lib'/name).unlink()
    for label in ['upstream','compact']:
        missing = launch(label)
        assert missing.returncode==127 and name.encode() in missing.stderr
