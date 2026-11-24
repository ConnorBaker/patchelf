"""Public path operations on a debug companion and a package with mixed-class providers."""
import os
import shutil


def check(reference, compact, work, run, name):
    d = work/'path-consumers'
    d.mkdir()
    debug, src, out = (d/n for n in ('companion.debug','client.so','output'))
    run(['objcopy','--only-keep-debug',work/'original',debug])
    for tool in (reference,compact):
        assert run([tool,'--print-rpath','--set-rpath','/new','--output',out,debug]).stdout == ''
        assert out.read_bytes() == debug.read_bytes()
        out.write_bytes(b'prior')
        proc = run([tool,'--print-needed','--print-execstack','--print-rpath','--output',out,debug],ok=False)
        assert proc.returncode and proc.stdout == 'execstack: -\n' and out.read_bytes() == b'prior'

    # The maintained four-format test builds a real AArch64 ELF32 DSO. On
    # other host architectures use the class-mismatched native header control.
    bad = d/'incompatible'
    bad.mkdir()
    genuine = work/'old'/name
    foreign = work/'four-formats/ilp32EL/dep.so'
    if foreign.is_file() and foreign.read_bytes()[18:20] == genuine.read_bytes()[18:20]:
        shutil.copyfile(foreign,bad/name)
    else:
        original = bytearray(genuine.read_bytes())
        original[4] = 3-original[4]
        (bad/name).write_bytes(original)
    regular = d/'regular-file'
    regular.write_text('not a directory')
    for other in ([],[regular]):
        path = ':'.join(map(str,[bad,*other,genuine.parent]))
        run([reference,'--set-rpath',path,'--output',src,work/'original'])
        assert run([work/'load',src]).stdout == '17\n'
        for tool in (reference,compact):
            for prints in ([],['--print-rpath','--print-execstack','--print-needed']):
                out.write_bytes(b'prior')
                p = run([tool,*prints,'--shrink-rpath','--output',out,src],ok=False)
                after = out.read_bytes()
                if prints:
                    assert after == bare
                    assert p.stdout == path+'\nexecstack: -\n'+(name+'\n' if not p.returncode else '')
                else:
                    bare = after
                if tool == compact and other:
                    assert p.returncode and after == b'prior' and os.strerror(20).lower() in p.stderr.lower()
                else:
                    assert p.returncode == 0
                    assert run([tool,'--print-rpath',out]).stdout.strip() == str(genuine.parent if tool==compact else bad)
                    app = run([work/'load',out],ok=False)
                    if tool == compact:
                        assert app.returncode == 0 and app.stdout == '17\n'
                    else:
                        assert app.returncode and 'wrong ELF class' in app.stderr
