"""Public path operations on a debug companion and a package with mixed-class providers."""
import os
import shutil


def check(reference, compact, work, run, name, library):
    d = work/'path-consumers'
    d.mkdir()
    empty_publication(reference, compact, d, run, library)
    current_directory(reference, compact, work, d, run, name, library)
    raw_directory(reference, compact, work, d, run, name, library)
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

def current_directory(reference, compact, work, d, run, name, library):
    allowed, second, empty = (d/n for n in ('allowed','second','empty'))
    for where in (allowed,second,empty):
        where.mkdir()
    for where,value in ((allowed,29),(second,41)):
        library(where/name, f'int package_value(void){{return {value};}}', '-Wl,-soname,'+name)

    def calls(file):
        results = [run([work/'load',file],cwd=where,ok=False) for where in (work/'old',second,empty)]
        return [int(r.stdout) if r.returncode==0 else None for r in results]

    # The same requesting DSO can have three different first providers.
    src, out = d/'client-cwd', d/'shrunk-cwd'
    for path, prefix in [(':'+str(allowed),None),(':'+str(allowed),''),(':'+str(allowed),str(allowed)),
                         (':'+str(allowed),':'+str(allowed)),(str(empty)+':',None)]:
        run([reference,'--set-rpath',path,'--output',src,work/'original'])
        assert calls(src) == [17,41,29 if str(allowed) in path else None]
        for tool in (reference,compact):
            options = ['--allowed-rpath-prefixes',prefix] if prefix is not None else []
            assert run([tool,'--print-rpath','--shrink-rpath',*options,'--output',out,src]).stdout == path+'\n'
            if tool == compact and not prefix:
                want = ':'+str(allowed) if str(allowed) in path else ':'
                values = [17,41,29 if str(allowed) in path else None]
            else:
                want = str(allowed) if str(allowed) in path else ''
                values = [29,29,29] if want else [None,None,None]
            assert run([tool,'--print-rpath',out]).stdout == want+'\n' and calls(out) == values

def raw_directory(reference, compact, work, d, run, name, library):
    first = d / os.fsdecode(b'first-\xfe')
    second = d / os.fsdecode(b'second-\xff')
    for directory, value in ((first, 13), (second, 37)):
        directory.mkdir()
        library(directory/name, f'int package_value(void){{return {value};}}', '-Wl,-soname,'+name)

    path = os.fsencode(first) + b':' + os.fsencode(second)
    operand, source, output = (d/n for n in ('raw-path', 'raw-source', 'raw-output'))
    operand.write_bytes(path)
    run([reference, '--set-rpath', '@'+str(operand), '--output', source, work/'original'])
    neighbor = d / 'first-�'
    neighbor.mkdir()
    library(neighbor/name, 'int package_value(void){return 53;}', '-Wl,-soname,'+name)
    for tool in (reference, compact):
        for directory, value in ((first, 13), (neighbor, 53)):
            spelling = os.fsencode(directory)
            args = ['--set-rpath', spelling, '--output', output, source]
            run([tool, *args], text=False)
            bare = output.read_bytes()
            assert run([tool, '--print-rpath', *args], text=False).stdout == path + b'\n'
            assert output.read_bytes() == bare
            assert run([tool, '--print-rpath', output], text=False).stdout == spelling + b'\n'
            assert run([work/'load', output]).stdout == f'{value}\n'
    for winner, value in ((first, 13), (second, 37)):
        assert run([work/'load', source]).stdout == f'{value}\n'
        for tool in (reference, compact):
            result = run([tool, '--print-rpath', '--shrink-rpath', '--output', output, source], text=False)
            assert result.stdout == path + b'\n'
            assert run([tool, '--print-rpath', output], text=False).stdout == os.fsencode(winner) + b'\n'
            assert run([work/'load', output]).stdout == f'{value}\n'
        if winner == first:
            (first/name).unlink()


def empty_publication(reference, compact, directory, run, library):
    old = 10**9
    for present in (False, True):
        source = directory / ('present.so' if present else 'absent.so')
        library(source, 'int answer(void){return 42;}', *(['-Wl,-rpath,'] if present else []))
        assert ('(RUNPATH)' in run(['readelf', '-Wd', source]).stdout) == present
        data = source.read_bytes()
        for tool in (reference, compact):
            for flag in ('--set-rpath', '--add-rpath'):
                args = [tool, '--no-clobber-old-sections', flag, '', source]
                os.utime(source, ns=(old, old))
                run(args)
                assert source.read_bytes() == data
                assert (source.stat().st_mtime_ns == old) == present
                source.chmod(0o444)
                if not os.access(source, os.W_OK):
                    assert (run(args, ok=False).returncode == 0) == present
                source.chmod(0o644)
