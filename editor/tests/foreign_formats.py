"""Exercise actual GNU ELF32/ELF64, both byte orders, in the same public reader."""
import os
import platform
import re
import struct
import shutil


def geometry(raw):
    """Read the ELF-specified table widths, offsets and field order independently."""
    wide = raw[4] == 2
    order = '<' if raw[5] == 1 else '>'
    def at(fmt, offset):
        return struct.unpack_from(order+fmt, raw, offset)
    po, so = at('QQ' if wide else 'II', 32 if wide else 28)
    ps, pn, ss, sn, ni = at('5H', 54 if wide else 42)
    sections = [at('IIQQQQIIQQ' if wide else '10I', so+i*ss) for i in range(sn)]
    strings = sections[ni][4]
    section, = [s for s in sections if raw.startswith(b'.interp\0', strings+s[0])]
    programs = []
    for i in range(pn):
        start = po+ps*i
        p = at('II6Q' if wide else '8I', start)
        k, off, va, pa, fs, ms = (p[0], *p[2:7]) if wide else p[:6]
        programs.append((k,off,va,pa,fs,ms,start+(24 if wide else 12)))
    return order, wide, section[3:6], programs


def observe(file, path):
    raw = file.read_bytes()
    _, _, section, rows = geometry(raw)
    p, = [r for r in rows if r[0] == 3]
    _,off,va,pa,fs,ms,_ = p
    body = path.encode()+b'\0'
    assert section == (va, off, len(body)) and fs == ms == len(body)
    assert raw[off:off+fs] == body
    load, = [l for l in rows if l[0] == 1 and
             l[2] <= va and va+fs <= l[2]+min(l[4],l[5])]
    assert off == load[1]+va-load[2]
    return va, pa, load


def physical_bases(src, out, overflow=False):
    raw = bytearray(src.read_bytes())
    order, wide, _, rows = geometry(raw)
    bits = 64 if wide else 32
    for k,_,va,_,_,ms,field in rows:
        if k in (1,3):
            pa = 2**bits-ms if overflow else va+(0x2000000 if k==1 else 0x1000000)
            struct.pack_into(order+('Q' if wide else 'I'),raw,field,pa)
    out.write_bytes(raw)
    out.chmod(src.stat().st_mode)


def guest_readers(run, assembler, ld, case, names):
    """A genuine AArch64 BE guest enters the interpreter chosen by its header."""
    qemu = os.environ.get('QEMU_AARCH64_BE') or shutil.which('qemu-aarch64_be')
    if not qemu:
        print('Big-endian guest execution skipped: set QEMU_AARCH64_BE to enable')
        return
    envdir = case/'guest'
    values = dict(zip(names,[43,47,51,53]))
    for name,value in values.items():
        path = envdir/name.lstrip('/')
        path.parent.mkdir(exist_ok=True, parents=True)
        asm, obj = case/'loader.s', case/'loader.o'
        asm.write_text(f'.text\n.global _start\n_start: mov x0, #{value}\n mov x8, #93\n svc #0\n')
        run([assembler,'-EB','-mabi=lp64','-o',obj,asm])
        run([*ld,'-e','_start','-o',path,obj])
    def invoke(file,name):
        result = run([qemu,'-L',envdir,file],ok=False)
        assert (result.returncode,result.stdout,result.stderr) == (values[name],'',''), result
    return invoke


def dynamic_roles(file, run):
    result = run(['readelf','-dW',file])
    assert not result.stderr, result.stderr
    rows = re.findall(r'^\s*0x[0-9a-f]+ \(([^)]+)\)\s*(.*)$',result.stdout,re.MULTILINE)
    return [(tag, text.split('[',1)[1].split(']',1)[0] if tag in ('RUNPATH','RPATH','SONAME','NEEDED') else None)
            for tag,text in rows]


def check(reference, compact, work, run):
    prefix = '' if platform.machine() in ('aarch64', 'arm64') else 'aarch64-linux-gnu-'
    assembler, linker = shutil.which(prefix+'as'), shutil.which(prefix+'ld')
    if not assembler or not linker:
        print('Four-format check skipped: AArch64 GNU assembler/linker unavailable')
        return
    where = work/'four-formats'
    where.mkdir()
    asm = where/'app.s'
    old = '/fixture/ld-test.so'
    asm.write_text(f'.section .interp,"a"\n.asciz "{old}"\n.text\n.global _start\n_start:\n  ret\n')
    reads = ['--print-needed', '--print-rpath', '--print-soname', '--print-os-abi', '--print-interpreter']
    for abi, order, emulation in [('ilp32','EL','32'), ('ilp32','EB','32b'), ('lp64','EL',''), ('lp64','EB','b')]:
        case = where/(abi+order)
        case.mkdir()
        obj, dep, src = case/'app.o', case/'dep.so', case/'target.so'
        run([assembler, '-mabi='+abi, '-'+order, '-o', obj, asm])
        ld = [linker, '-m', 'aarch64linux'+emulation, '-shared']
        run([*ld,'-soname','libdep.so','-o',dep,obj])
        run([*ld,'-soname','libtarget.so','--enable-new-dtags','-rpath','/read/test',
             '--no-as-needed',dep,obj,'-o',src])
        initial = src.read_bytes()
        assert initial[4:6] == bytes([1 if abi=='ilp32' else 2, 1 if order=='EL' else 2])
        known = old+'\nSystem V\nlibtarget.so\n/read/test\nlibdep.so\n'
        paths = [old, '/fixture/ld-mock.so', '/ld', '/fixture/longer-loader.so']
        guest = guest_readers(run,assembler,ld,case,paths) if (abi,order)==('lp64','EB') else None
        if guest:
            guest(src,old)
        observe(src, old)
        roles = dynamic_roles(src,run)
        assert [(t,v) for t,v in roles if v is not None] == [
            ('NEEDED','libdep.so'),('SONAME','libtarget.so'),('RUNPATH','/read/test')]
        changed = [
            ('RUNPATH',['--set-rpath','/other'],'--print-rpath'),
            ('SONAME',['--set-soname','libchanged.so'],'--print-soname'),
            ('NEEDED',['--replace-needed','libdep.so','libnew.so'],'--print-needed'),
        ]
        for label, tool in [('upstream',reference), ('compact',compact)]:
            out = case/label
            assert run([tool,*reads,'--output',out,src]).stdout == known
            assert out.read_bytes() == initial
            run([tool,'--set-interpreter',old,'--set-soname','libtarget.so','--set-rpath','/read/test',
                 '--output',out,src])
            assert out.read_bytes() == initial
            run([tool,'--set-os-abi','linux','--output',out,src])
            assert out.read_bytes() == initial[:7]+b'\x03'+initial[8:]
            for path in paths:
                run([tool,'--set-interpreter',path,'--output',out,src])
                observe(out,path)
                assert run([tool,'--print-interpreter',out]).stdout == path+'\n'
                if guest:
                    guest(out,path)
            for target,args,query in changed:
                run([tool,*args,'--output',out,src])
                assert dynamic_roles(out,run) == [(t,args[-1] if t==target else v) for t,v in roles]
                assert run([tool,query,out]).stdout == args[-1]+'\n'
                assert src.read_bytes() == initial

        removed, repeated = case/'removed', case/'repeated'
        for args, omitted in [(['--remove-rpath'], 'RUNPATH'), (['--remove-needed','libdep.so'], 'NEEDED')]:
            run([compact,*args,'--output',removed,src])
            assert dynamic_roles(removed,run) == [(t,v) for t,v in roles if t != omitted]
            run([compact,*args,'--output',repeated,removed])
            assert repeated.read_bytes() == removed.read_bytes()

        # Linux does not derive p_paddr from VA. Exercise an unequal declared
        # physical base, including preservation in place and translation on move.
        modified, out = case/'physical', case/'physical-out'
        physical_bases(src,modified)
        oldva,oldpa,_ = observe(modified,old)
        original_loads = {r[2]:r[3] for r in geometry(modified.read_bytes())[3] if r[0] == 1}
        for path in paths[1:]:
            run([compact,'--set-interpreter',path,'--output',out,modified])
            va,pa,load = observe(out,path)
            assert load[3] == original_loads[load[2]]
            assert pa == (oldpa if oldva==va else original_loads[load[2]]+va-load[2])
            if guest:
                guest(out,path)
        # A separate exported object owns the entire old spelling. A changed
        # interpreter must move without changing that object's mapped bytes.
        owned, marked, obj = case/'owned', case/'owned.s', case/'owned.o'
        marked.write_text(asm.read_text().replace('.asciz', '.global old_loader\n'
            '.type old_loader,%object\nold_loader:\n.asciz').replace('.text',
            '.size old_loader, .-old_loader\n.text'))
        run([assembler,'-mabi='+abi,'-'+order,'-o',obj,marked])
        run([*ld,'-o',owned,obj])
        # System V leaves p_paddr unspecified. Use the destination LOAD's
        # translation if representable, else keep the original PT_INTERP word.
        # Virtual and file coordinates continue to select the actual pathname.
        limit = 1 << (32 if abi=='ilp32' else 64)
        for overflow in [False,True]:
            physical_bases(owned,modified,overflow)
            oldva,oldpa,_ = observe(modified,old)
            if guest:
                guest(modified,old)
            run([compact,'--set-interpreter',paths[-1],'--output',out,modified])
            va,pa,load = observe(out,paths[-1])
            assert run([compact,'--print-interpreter',out]).stdout == paths[-1]+'\n'
            old_loads = {r[2]:r[3] for r in geometry(modified.read_bytes())[3] if r[0]==1}
            affine = old_loads[load[2]]+va-load[2]
            assert va != oldva and (affine >= limit) == overflow
            assert pa == (oldpa if overflow else affine)
            for file in [modified,out]:
                symbol, = [line.split() for line in run(['readelf','--dyn-syms','-W',file]).stdout.splitlines()
                           if line.endswith(' old_loader')]
                assert (int(symbol[1],16),int(symbol[2]),symbol[3]) == (oldva,len(old)+1,'OBJECT')
            raw = out.read_bytes()
            _,_,_,rows = geometry(raw)
            owner, = [l for l in rows if l[0]==1 and l[2]<=oldva and oldva+len(old)+1<=l[2]+l[4]]
            at = owner[1]+oldva-owner[2]
            assert raw[at:at+len(old)+1] == old.encode()+b'\0'
            if guest:
                guest(out,paths[-1])
