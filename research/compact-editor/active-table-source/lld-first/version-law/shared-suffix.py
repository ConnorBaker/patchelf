"""A small GNU version hierarchy sharing the four parent records of five definitions."""
from pathlib import Path
import hashlib
import shutil
import struct
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent / 'version-count'))
from cases import DEF, SH, SHARED, U32, table
from parents import names

versions = [f'P{i}' for i in range(1,5)] + [f'C{i}' for i in range(1,6)]
runpath = '/some/new/library/path'


def run(*args, cwd, check=True):
    return subprocess.run(args, cwd=cwd, check=check, capture_output=True)


def test(work, native):
    assert hashlib.sha256(native.read_bytes()).hexdigest() == SHARED
    lib = work/'libfamily.so'
    operand = work/'published.so'
    (work/'family.c').write_text(''.join(f'int f{i}(void) {{return {i};}}\n' for i in range(9)))
    (work/'family.map').write_text(''.join(
        f'{v} {{ global: f{i};' + (' local: *;' if i == 0 else '') + ' }' +
        (' P1 P2 P3 P4' if v.startswith('C') else '') + ';\n' for i,v in enumerate(versions)))
    (work/'main.c').write_text('#include <stdio.h>\n' +
        ''.join(f'extern int f{i}(void);\n' for i in range(9)) +
        'int main(void) {printf("'+ ' '.join(['%d']*9) +'\\n",'+','.join(f'f{i}()' for i in range(9))+');}\n')
    run('cc','-fuse-ld=bfd','-shared','-fPIC','family.c','-Wl,--version-script=family.map,-rpath,/old,-soname,libfamily.so','-o',lib,cwd=work)
    run('cc','main.c','-L.','-lfamily','-Wl,-rpath,$ORIGIN','-o','app',cwd=work)
    required = run('readelf','-sDW','app',cwd=work).stdout
    for i,v in enumerate(versions):
        assert f'f{i}@{v} '.encode() in required
    original = lib.read_bytes()
    at,old_size,n = table(original,DEF)
    rows = names(lib)
    labels = [[s for _,s in row] for row in rows]
    assert [ls[0] for ls in labels] == ['libfamily.so',*versions]
    assert len(set(tuple(ls[1:]) for ls in labels[-5:])) == 1
    assert set(labels[-1][1:]) == set(versions[:4]) and n == 10
    shoff, = struct.unpack_from('<Q',original,40)
    width,count = struct.unpack_from('<HH',original,58)
    sec, = [shoff+i*width for i in range(count) if SH.unpack_from(original,shoff+i*width)[1]==DEF]
    packed = bytearray(old_size)
    former = at
    common = 28*n
    for i,row in enumerate(rows):
        head = 20*i
        own = 20*n+8*i
        packed[head:head+20] = original[former:former+20]
        former += U32.unpack_from(original,former+16)[0]
        struct.pack_into('<II',packed,head+12,own-head,20 if i+1<n else 0)
        struct.pack_into('<II',packed,own,U32.unpack_from(original,row[0][0])[0],common-own if len(row)>1 else 0)
    for i,(a,_) in enumerate(rows[-1][1:]):
        struct.pack_into('<II',packed,common+i*8,U32.unpack_from(original,a)[0],8 if i<3 else 0)
    used = common+32
    assert used == 312 and n + sum(map(len,rows)) == 40
    for label,size,accepted in [('ordinary',old_size,True),('shared+8',used+8,True),('shared',used,False)]:
        body = bytearray(original)
        if label != 'ordinary':
            body[at:at+old_size] = packed
            struct.pack_into('<Q',body,sec+32,size)
        lib.write_bytes(body)
        observed = names(lib)
        assert [[s for _,s in row] for row in observed] == labels
        suffixes = {tuple(a for a,_ in row[1:]) for row in observed[-5:]}
        assert len(suffixes) == (5 if label=='ordinary' else 1)
        listing = run('readelf','-VW',lib,cwd=work).stdout.decode()
        for i,name in enumerate(labels[-1][1:],start=1):
            assert listing.count(f'Parent {i}: {name}\n') == 5
        assert run('./app',cwd=work).stdout == b'0 1 2 3 4 5 6 7 8\n'
        assert run(native,'--print-rpath',lib,cwd=work).stdout == b'/old\n'
        published = None
        for print_first in [False, True]:
            lib.write_bytes(body)
            operand.write_bytes(b'sentinel')
            flags = ['--print-rpath'] if print_first else []
            edit=run(native,*flags,'--set-rpath',runpath,'--output',operand,lib,cwd=work,check=False)
            assert (edit.returncode==0)==accepted, (label,edit.stderr)
            assert edit.stdout == (b'/old\n' if print_first else b''), (label,edit.stdout)
            if accepted:
                if print_first:
                    assert operand.read_bytes() == published
                else:
                    published = operand.read_bytes()
                assert run(native,'--print-rpath',operand,cwd=work).stdout==(runpath+'\n').encode()
                shutil.copyfile(operand,lib)
                assert run('./app',cwd=work).stdout == b'0 1 2 3 4 5 6 7 8\n'
                assert [[s for _,s in row] for row in names(lib)] == labels
            else:
                assert operand.read_bytes()==b'sentinel' and lib.read_bytes()==body
                assert edit.stderr == b'patchelf: overlapping version records\n',edit.stderr
            print(label,size,print_first,edit.returncode,edit.stdout.decode().strip(),edit.stderr.decode().strip())


if __name__=='__main__':
    native=Path(sys.argv[1]).resolve() if len(sys.argv)>1 else here.parents[4]/'editor/.lake/build/bin/patchelf-versioned'
    with tempfile.TemporaryDirectory(prefix='patchelf-version-hierarchy-') as tmp:
        test(Path(tmp),native)
