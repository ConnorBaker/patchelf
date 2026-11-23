"""Exercise actual GNU ELF32/ELF64, both byte orders, in the same public reader."""
import platform
import shutil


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
        changed = [
            ('--set-interpreter','/fixture/ld-mock.so','--print-interpreter'),
            ('--set-interpreter','/ld','--print-interpreter'),
            ('--set-interpreter','/fixture/longer-loader.so','--print-interpreter'),
            ('--set-rpath','/other','--print-rpath'),
            ('--set-soname','libchanged.so','--print-soname'),
            ('--replace-needed',('libdep.so','libnew.so'),'--print-needed'),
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
            for opt, operand, query in changed:
                args = operand if isinstance(operand,tuple) else (operand,)
                out.write_bytes(b'previous bytes')
                result = run([tool,opt,*args,'--output',out,src],ok=False)
                if label == 'compact' and (abi,order) != ('lp64','EL'):
                    assert result.returncode and not result.stdout and result.stderr, result
                    assert out.read_bytes() == b'previous bytes'
                else:
                    assert (result.returncode,result.stdout,result.stderr) == (0,'',''), result
                    assert run([tool,query,out]).stdout == args[-1]+'\n'
                assert src.read_bytes() == initial
