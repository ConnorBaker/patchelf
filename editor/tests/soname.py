"""Observe the last active SONAME separately from a linker's recorded NEEDED name."""
import os
import struct
import subprocess
import sys
from named_paths import independent_pool


def check(reference, compact, work, library, run, dynamic, sections):
    pkg = work / 'soname'
    pkg.mkdir()
    old, new = b'libold.so', b'libchosen-long.so'
    provider, absent = pkg/'provider.so', pkg/'absent.so'
    body = 'int soname_value(void) { return 37; }'
    library(provider, body, '-Wl,-soname,libold.so,-rpath,libearlier.so')
    library(absent, body, '-Wl,-rpath,libearlier.so')

    def names(file, tag):
        data = file.read_bytes()
        pool, words, _ = dynamic(data)
        return [pool[i:pool.index(0, i)] for pos in words.get(tag, [])
                for i, in [struct.unpack_from('<Q', data, pos)]]

    def duplicate(file, same):
        data = bytearray(provider.read_bytes())
        start, = [s[4] for s in sections(data)[2] if s[1] == 6]
        pool, words, _ = dynamic(data)
        slot = max(p for ps in words.values() for p in ps) + 8
        assert slot >= start and data[slot:slot+32] == bytes(32)
        struct.pack_into('<QQ', data, slot, 14, pool.index(old if same else b'libearlier.so'))
        file.write_bytes(data)

    duplicates = [pkg/'different', pkg/'same']
    for i, file in enumerate(duplicates):
        duplicate(file, bool(i))
    etexec = pkg/'exec'
    run(['cc', '-no-pie', '-x', 'c', '-', '-o', etexec], data='int main(void) { return 0; }')
    assert struct.unpack_from('<H', etexec.read_bytes(), 16)[0] == 2
    host_loader = subprocess.check_output([reference, '--print-interpreter', etexec]).rstrip(b'\n')
    at = pkg/'raw-name'
    at.write_bytes(b'@literal-\xff.so')
    # The GNU link editor and glibc use the resident SONAME when the named table disagrees.
    original = (work/'original').read_bytes()
    pool, words, _ = dynamic(original)
    split = pkg/'two-owners.so'
    split.write_bytes(independent_pool(original,pool.replace(b'libguest.so',b'libquery.so'),sections))
    client = pkg/'resident-client.so'
    library(client,'extern int observe(void); int call(void){return observe();}',str(split))
    assert b'libguest.so' in names(client,1)
    def resident(file, importer=client):
        return run([sys.executable,'-c',"""import ctypes as c,sys
provider=c.CDLL(sys.argv[1])
try: importer=c.CDLL(sys.argv[2])
except OSError as e:
    assert str(e).startswith("libguest.so:")
    print("missing")
else: print(importer.call())
""",file,importer],cwd=pkg).stdout.strip()
    assert resident(split)=='17'
    equal = pkg/'equal-owners.so'
    equal.write_bytes(independent_pool(original,pool,sections))
    for keep in ([],['--no-clobber-old-sections']):
        os.utime(equal,ns=(10**9,10**9))
        before = equal.read_bytes()
        assert run([compact,*keep,'--set-soname','libguest.so',equal]).stdout==''
        assert equal.read_bytes()==before and equal.stat().st_mtime_ns==10**9
        copied=pkg/'identity-output.so'
        result=run([compact,'--print-soname',*keep,'--set-soname','libguest.so','--output',copied,equal])
        assert result.stdout=='libguest.so\n' and copied.read_bytes()==before and resident(copied)=='17'

    future=b'libfuture-owner.so'
    for advertised in (future,b'x'+future[1:]):
        source=pkg/'future-index.so'
        source.write_bytes(independent_pool(original,pool.replace(b'libguest.so',b'libquery.so')+advertised+bytes(1),sections))
        output=pkg/'future-output.so'
        for flags in ([],['--print-soname']):
            output.write_bytes(b'prior')
            result=run([compact,*flags,'--set-soname',future,'--output',output,source],ok=False)
            assert result.stdout==('libquery.so\n' if flags else '')
            if advertised!=future:
                assert result.returncode and output.read_bytes()==b'prior'
                continue
            assert not result.returncode and not result.stderr and names(output,14)==[future]
            assert run([reference,'--print-soname',output]).stdout==os.fsdecode(future)+'\n'
            if flags: assert output.read_bytes()==prior
            else: prior=output.read_bytes()
        if advertised==future:
            fresh_client=pkg/'future-client.so'
            library(fresh_client,'extern int observe(void); int call(void){return observe();}',str(output))
            assert names(fresh_client,1)==[future] and resident(output,fresh_client)=='17'

    ds, = [row for row in sections(original)[2] if row[1]==6]
    terminal=next(i for i in range(ds[4],ds[4]+ds[5],16) if struct.unpack_from('<Q',original,i)[0]==0)
    assert original[terminal:terminal+32]==bytes(32)
    earlier=bytearray(original)
    struct.pack_into('<QQ',earlier,terminal,14,struct.unpack_from('<Q',original,words[14][0])[0])
    struct.pack_into('<Q',earlier,words[14][0],len(pool))
    stale=pkg/'stale-earlier-soname.so'
    stale.write_bytes(earlier)
    assert resident(stale)=='17'
    dep=b'libfirst.so'
    desc=dep+b'\0='+os.fsencode(work/'old'/os.fsdecode(dep))+b'\0\0'
    record=struct.pack('<III6s2x',6,len(desc),0x63a86cb6,b'NixOS\0')+desc
    record+=bytes(-len(record)%4)
    def note(file):
        data=file.read_bytes()
        rows=sections(data)[2]
        names_row=rows[struct.unpack_from('<H',data,62)[0]]
        labels=data[names_row[4]:names_row[4]+names_row[5]]
        owner,=[r for r in rows if labels[r[0]:].split(bytes(1),1)[0]==b'.note.nixos.ldcache']
        assert data[owner[4]:owner[4]+owner[5]]==record
        pos=struct.unpack_from('<Q',data,32)[0]
        step,num=struct.unpack_from('<HH',data,54)
        segments=(struct.unpack_from('<IIQQQQQQ',data,pos+i*step) for i in range(num))
        assert any(r[0]==4 and record in data[r[2]:r[2]+r[5]] for r in segments)
    for label, editor in [('upstream', reference), ('compact', compact)]:
        out = pkg/(label+'.so')
        def invoke(file, *args):
            result = subprocess.run([editor, *args, '--output', out, file], capture_output=True)
            assert (result.returncode, result.stderr) == (0, b''), result
            return result.stdout
        assert invoke(absent,'--print-soname')==b'' and out.read_bytes()==absent.read_bytes()
        assert invoke(split,'--print-soname')==b'libquery.so\n' and out.read_bytes()==split.read_bytes()
        assert resident(out)=='17'
        for original_file in [work/'original',stale,split]:
            for flags in [[],['--print-soname']]:
                out.write_bytes(b'prior')
                result=run([editor,*flags,'--build-resolution-cache','--output',out,original_file],ok=False)
                if original_file==stale and flags:
                    assert result.returncode and not result.stdout and 'index out of bounds' in result.stderr
                    assert out.read_bytes()==b'prior'
                    continue
                want='libquery.so' if original_file==split else 'libguest.so'
                assert result.stdout==(want+'\n' if flags else '')
                if original_file==split and label=='compact':
                    assert result.returncode and out.read_bytes()==b'prior'
                    continue
                assert result.returncode==0 and not result.stderr
                note(out)
                assert resident(out)==('missing' if original_file==split else '17')
                if flags: assert out.read_bytes()==bare
                else: bare=out.read_bytes()
        for name in ('libquery.so','libguest.so'):
            for flags in [[],['--no-clobber-old-sections']]:
                out.write_bytes(b'prior')
                result=run([editor,'--print-soname',*flags,'--set-soname',name,'--output',out,split],ok=False)
                assert result.stdout=='libquery.so\n'
                if label=='compact':
                    why = ('emitted SONAME differs' if name=='libguest.so' else
                           'named old-path owners disagree' if flags else 'string table index out of bounds')
                    assert result.returncode and result.stderr==f'patchelf: {why}\n'
                    assert out.read_bytes()==b'prior'
                else:
                    assert not result.returncode and not result.stderr and resident(out)=='17'
                    assert subprocess.check_output([reference,'--print-soname',out])==name.encode()+b'\n'
                inplace=pkg/'identity.so'
                inplace.write_bytes(split.read_bytes())
                os.utime(inplace,ns=(10**9,10**9))
                before=run([editor,*flags,'--set-soname',name,inplace],ok=False)
                assert before.returncode==result.returncode and not before.stdout
                untouched=label=='compact' or name=='libquery.so'
                assert (inplace.read_bytes()==split.read_bytes())==untouched
                assert (inplace.stat().st_mtime_ns==10**9)==untouched
        for src, prev, retained in [(provider, old, []), (absent, None, []),
                (duplicates[0], b'libearlier.so', [old]), (duplicates[1], old, [old])]:
            assert invoke(src, '--set-soname', 'ignored', '--print-soname', '--set-soname', new) == (
                prev+b'\n' if prev else b'')
            assert names(out, 14) == retained+[new] and names(out, 29) == [b'libearlier.so']
            if prev is None:
                assert next(iter(dynamic(out.read_bytes())[1])) == 14
            again = pkg/(label+'-copy')
            run([editor, '--set-soname', new, '--output', again, out])
            assert again.read_bytes() == out.read_bytes()
            # GNU ld consumes the changed provider at static link time. Then glibc
            # must resolve that new NEEDED through the recorded package-local RUNPATH.
            guest = pkg/(label+'-app')
            run(['cc', '-fuse-ld=bfd', '-x', 'c', '-', '-x', 'none', out, '-Wl,-rpath,$ORIGIN', '-o', guest],
                data='extern int soname_value(void); int main(void) { return soname_value(); }')
            assert new in names(guest, 1) and old not in names(guest, 1)
            link = pkg/os.fsdecode(new)
            link.symlink_to(out.name)
            result = subprocess.run([guest], capture_output=True, env={'LC_ALL':'C'})
            link.unlink()
            assert (result.returncode, result.stdout, result.stderr) == (37,b'',b''), result
            assert subprocess.run([guest], capture_output=True, env={'LC_ALL':'C'}).returncode != 37

        assert invoke(absent, '--print-soname', '--set-soname', '') == b''
        assert names(out, 14) == [b'']
        assert subprocess.check_output([editor, '--print-soname', out]) == b''
        assert invoke(provider, '--set-soname', '@'+str(at)) == b''
        assert names(out, 14) == [at.read_bytes()]
        assert subprocess.check_output([editor, '--print-soname', out]) == at.read_bytes()+b'\n'
        for value in (b'name\n', b'name\0', b'name\0suffix'):
            raw = pkg/'bytes'
            raw.write_bytes(value)
            out.write_bytes(b'untouched')
            result = subprocess.run([editor, '--set-soname', '@'+str(raw), '--output', out, provider], capture_output=True)
            if label == 'compact' and b'\0' in value:
                assert result.returncode and b'embedded NUL' in result.stderr and out.read_bytes() == b'untouched'
            else:
                assert (result.returncode, result.stdout, result.stderr) == (0, b'', b''), result
                assert subprocess.check_output([editor, '--print-soname', out]) == value.split(b'\0')[0]+b'\n'
                if b'\0' in value:
                    assert value+b'\0' in dynamic(out.read_bytes())[0]

        renamed = pkg/'unnamed'
        for kind in (6, 3):
            data = bytearray(provider.read_bytes())
            sh, stride, rows = sections(data)
            ds, = [i for i, r in enumerate(rows) if r[1] == 6]
            ordinal = ds if kind == 6 else rows[ds][6]
            struct.pack_into('<I', data, sh+ordinal*stride, 0)
            renamed.write_bytes(data)
            out.write_bytes(b'untouched')
            miss = subprocess.run([editor,'--print-soname','--set-soname',new,'--output',out,renamed], capture_output=True)
            assert miss.returncode and not miss.stdout and miss.stderr and out.read_bytes() == b'untouched', miss

        # The genuine linked owner keeps its .dynstr name. Earlier section-name
        # election nevertheless reads a different string from an independent pool.
        data = bytearray(provider.read_bytes())
        sh, stride, rows = sections(data)
        ds, = [r for r in rows if r[1] == 6]
        original_pool = rows[ds[6]]
        assert ds[6] > 1 and original_pool[1] == 3
        alternate = dynamic(data)[0].replace(old, b'libalt.so')
        struct.pack_into('<I', data, sh+stride, original_pool[0])
        struct.pack_into('<QQ', data, sh+stride+24, len(data), len(alternate))
        renamed.write_bytes(data+alternate)
        out.write_bytes(b'untouched')
        shadow = subprocess.run([editor, '--print-soname', '--output', out, renamed], capture_output=True)
        assert (shadow.returncode, shadow.stdout, shadow.stderr) == (0,b'libalt.so\n',b''), shadow
        assert out.read_bytes() == renamed.read_bytes()

        assert invoke(etexec, '--set-soname', new, '--print-soname') == b''
        assert out.read_bytes() == etexec.read_bytes()

        # A real PIE admits all three operations. Use its actual interpreter to combine
        # the command actions; derive stdout order independently of literal flag order.
        pie = pkg/(label+'-pie')
        a, b = pkg/(label+'-ldA'), pkg/(label+'-ldB')
        for loader in (a, b):
            loader.symlink_to(os.fsdecode(host_loader))
        run(['cc', '-fuse-ld=bfd', '-fPIE', '-pie', '-x', 'c', '-', '-Wl,-soname,libpie.so,-rpath,/old',
             f'-Wl,--dynamic-linker={a}', '-o', pie],
            data='int main(void) { return 23; }')
        assert invoke(pie, '--print-rpath', '--set-rpath', '/new', '--set-interpreter', b,
                      '--set-soname', new, '--print-soname', '--print-interpreter') == os.fsencode(a)+b'\nlibpie.so\n/old\n'
        assert names(out, 14) == [new] and names(out, 29) == [b'/new']
        assert subprocess.check_output([editor, '--print-interpreter', out]) == os.fsencode(b)+b'\n'
        a.unlink()
        assert subprocess.run([out], capture_output=True, env={'LC_ALL':'C'}).returncode == 23
