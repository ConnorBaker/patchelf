"""Running SET laws for independently elected, allocated ELF string tables."""
import os
import struct


def independent_pool(original_bytes, raw, sections, memory_only=False):
    """Replace the first named .dynstr independently of the original linked and mapped pool."""
    shoff, stride, ss = sections(original_bytes)
    ds, = [s for s in ss if s[1] == 6]
    pool = ss[ds[6]]
    names_idx, = struct.unpack_from('<H',original_bytes,62)
    names = ss[names_idx]
    phoff, = struct.unpack_from('<Q',original_bytes,32)
    assert struct.unpack_from('<I',original_bytes,phoff)[0] == 1
    start, = struct.unpack_from('<Q',original_bytes,phoff+32)
    assert struct.unpack_from('<Q',original_bytes,phoff+40)[0] == start
    payload_at = (start+7)&~7
    data=bytearray(original_bytes)
    table=bytearray(data[shoff:shoff+stride*len(ss)])
    struct.pack_into('<I',table,ds[6]*stride,names[5])
    strings=data[names[4]:names[4]+names[5]]+b'linked-dynamic-strings\0'
    struct.pack_into('<QQ',table,names_idx*stride+24,len(data),len(strings))
    data.extend(strings)
    data.extend(bytes(-len(data)%8))
    row=list(pool)
    if memory_only:
        row[1:4] = (8,0,0)
    else:
        end=payload_at+len(raw)
        assert data[start:end] == bytes(end-start)
        struct.pack_into('<QQ',data,phoff+32,end,end)
        data[payload_at:end]=raw
        row[3:6]=(payload_at,payload_at,len(raw))
    table.extend(struct.pack('<II4QII2Q',*row))
    struct.pack_into('<Q',data,40,len(data))
    struct.pack_into('<H',data,60,len(ss)+1)
    return data+table


def check(reference, candidate, work, run, library, sections, dynamic):
    original = '$ORIGIN/owner-original-directory'
    short = '$ORIGIN/owner-new'
    long = '$ORIGIN/' + 'owner-long-directory-' + 'x'*55
    soname = 'libowner.so'
    for path, answer in [(original,17),(short,29),(long,47)]:
        directory = work / path.split('/')[1]
        directory.mkdir()
        library(directory/soname, f'int answer(void){{return {answer};}}', '-Wl,-soname,'+soname)
    base = work/'owner-source.so'
    library(base, 'extern int answer(void);int observe(void){return answer();}',
            '-Wl,--enable-new-dtags,-rpath,'+original,'-L'+str(work/original.split('/')[1]),'-lowner')
    original_bytes = base.read_bytes()
    def image(future, old_named=original, memory_only=False):
        # Keep the original linked/runtime pool and give the name .dynstr its own entry.
        raw=bytearray(dynamic(original_bytes)[0])
        at=raw.index(original.encode()+bytes(1))
        raw[at:at+len(old_named)+1]=old_named.encode()+bytes(1)
        raw+=future.encode()+bytes(1)
        return independent_pool(original_bytes,raw,sections,memory_only)
    src=work/'owner-input.so'
    out=work/'owner-output.so'
    def exercise(tool, text, expected, guest=None, flags=()):
        before=src.read_bytes()
        out.write_bytes(b'prior')
        p=run([tool,'--print-rpath',*flags,'--set-rpath',text,'--output',out,src],ok=False)
        assert p.stdout==expected+'\n' and src.read_bytes()==before
        if guest is None:
            assert p.returncode and out.read_bytes()==b'prior'
        else:
            assert p.returncode==0 and not p.stderr
            assert run([reference,'--print-rpath',out]).stdout==text+'\n'
            assert run([work/'load',out]).stdout==f'{guest}\n'
            printed = out.read_bytes()
            if tool == candidate:
                linked, rows, _ = dynamic(printed)
                offset, = struct.unpack_from('<Q', printed, (rows.get(29) or rows[15])[-1])
                assert linked.find(bytes(1), offset) >= 0
                assert linked[offset:].split(bytes(1), 1)[0] == os.fsencode(text)
            out.write_bytes(b'prior')
            bare = run([tool, *flags, '--set-rpath', text, '--output', out, src])
            assert not bare.stdout and out.read_bytes() == printed

    for future in [long,'x'+long[1:]]:
        src.write_bytes(image(future))
        assert run([work/'load',src]).stdout=='17\n'
        exercise(reference,long,original,47)
        exercise(candidate,long,original,47 if future==long else None)
        exercise(candidate,short,original)
        exercise(reference,short,original,17)
    src.write_bytes(image(long, short))
    for tool in (reference, candidate):
        for target, events in ((short, []), (original, [f"new rpath is '{original}'"])):
            args = ['--print-rpath','--set-rpath',target,'--output',out,src]
            out.write_bytes(b'prior')
            quiet = run([tool, *args], ok=False)
            expected = out.read_bytes()
            out.write_bytes(b'prior')
            traced = run([tool, '--debug', *args], ok=False)
            assert (traced.returncode, traced.stdout, out.read_bytes()) == (quiet.returncode, short+'\n', expected)
            assert [line for line in traced.stderr.splitlines() if line.startswith("new rpath is '")] == events
    exercise(candidate,short,short,29)
    exercise(candidate,original,short)
    exercise(candidate,long,short,47)
    src.write_bytes(image(long))
    before=src.read_bytes()
    os.utime(src,ns=(10**9,10**9))
    result=run([candidate,'--no-clobber-old-sections','--set-rpath',original,src])
    assert not result.stdout and not result.stderr and src.read_bytes()==before and src.stat().st_mtime_ns==10**9
    exercise(candidate,original,original,17,['--no-clobber-old-sections'])
    exercise(candidate,original,original,None,['--no-clobber-old-sections','--force-rpath'])
    src.write_bytes(image(long,memory_only=True))
    exercise(reference,short,original,29)
    exercise(candidate,short,original,29)
    exercise(candidate,long,original)
