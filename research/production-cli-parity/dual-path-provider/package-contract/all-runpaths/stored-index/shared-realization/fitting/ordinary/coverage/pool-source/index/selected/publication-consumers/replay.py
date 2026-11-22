"""Reconstruct the paired layouts using the selected editor and upstream source."""
import argparse
import hashlib
import json
import runpy
import stat
import struct
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
UPSTREAM = '2b4b49d36b62690860414dd127f567be4f1f3208'
BINARY = 'd90c3369ad462f0039e070e06f583b048013151c24dee11e5adab1298004593c'
INSTALLED = 'e7808cb1d5adf241cb251ac0cb0f3b4497f404880aca38338126d740e64d567f'


def sha(data):
    return hashlib.sha256(data).hexdigest()


def zero_comment(src):
    data = bytearray(src.read_bytes())
    assert data[0x10006c:0x100074] == b' (conda-'
    data[0x10006c:0x100074] = bytes(8)
    return data


def enroll_header_byte(data, offset):
    image = bytearray(data)
    table, = struct.unpack_from('<Q', image, 32)
    stride, count = struct.unpack_from('<HH', image, 54)
    [entry] = [table+i*stride for i in range(count)
               if struct.unpack_from('<I', image, table+i*stride)[0] == 0x6474e551]
    struct.pack_into('<IIQQQQQQ', image, entry, 0x60000001, 4, offset, offset, offset, 1, 1, 1)
    return image


def os_cases(work, native, source, preferred, moved, provider):
    reference = json.loads((HERE/'os-witness.json').read_text())
    source_bytes, preferred_bytes, moved_bytes = [p.read_bytes() for p in (source, preferred, moved)]
    for offset in [40,43,96]:
        watched = work/f'os-{offset}'
        output = work/'destination'
        watched.write_bytes(enroll_header_byte(source_bytes,offset))
        original_hash = sha(watched.read_bytes())
        output.write_bytes(b'previous destination')
        output.chmod(0o640)
        before = output.stat()
        cp = subprocess.run([native,'--force-rpath','--set-rpath','$ORIGIN/../lib',
                             '--output',output,watched],capture_output=True,text=True)
        assert sha(watched.read_bytes()) == original_hash
        if offset == 40:
            assert cp.returncode == 1 and 'search-path edit changes an OS-specific program payload' in cp.stderr
            assert output.read_bytes()==b'previous destination'
            after = output.stat()
            assert (stat.S_IMODE(after.st_mode),after.st_mtime_ns)==(0o640,before.st_mtime_ns)
            alternate = work/'qualified'
            alternate.write_bytes(enroll_header_byte(moved_bytes,offset))
            assert source_bytes[offset]==alternate.read_bytes()[offset]!=preferred_bytes[offset]
            assert sha(alternate.read_bytes())==reference['files']['qualified-move']['sha256']
            compare = runpy.run_path(str(HERE/'package.py'))['compare']
            assert compare({'original':watched,'qualified-move':alternate},provider)==reference
        else:
            assert cp.returncode==0 and output.read_bytes()[offset]==source_bytes[offset]
            assert (source_bytes[offset]==moved_bytes[offset]) == (offset==43)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ['repo', 'native', 'installed', 'provider']:
        parser.add_argument('--'+name, type=Path, required=True)
    args = parser.parse_args()
    expected = json.loads((HERE/'results.json').read_text())
    assert sha(args.installed.read_bytes()) == INSTALLED
    with tempfile.TemporaryDirectory(prefix='patchelf-two-editors-') as tmp:
        work = Path(tmp)
        native = work/'lean'
        if args.native.suffix == '.zst':
            with native.open('wb') as out:
                subprocess.run(['zstd','-dc',args.native],stdout=out,check=True)
        else:
            shutil.copyfile(args.native,native)
        assert sha(native.read_bytes()) == BINARY
        native.chmod(0o700)
        for name in ['patchelf.cc','patchelf.h','elf.h']:
            (work/name).write_bytes(subprocess.check_output(['git','-C',args.repo,'show',UPSTREAM+':src/'+name]))
        ref = work/'reference'
        subprocess.run(['g++','-std=c++17','-O2','-o',ref,work/'patchelf.cc'],check=True)
        source = work/'original'
        source.write_bytes(zero_comment(args.installed))
        def edit(editor, src, output):
            subprocess.run([editor,'--force-rpath','--set-rpath','$ORIGIN/../lib',
                            '--output',output,src],check=True)
        stock, preferred, moved, upstream = [work/n for n in ['stock','preferred','moved','upstream']]
        edit(native,args.installed,stock)
        edit(native,source,preferred)
        edit(ref,source,upstream)
        # Same bytes returned by the independently qualified pool mover on the changed original.
        moved.write_bytes(zero_comment(stock))
        assert sha(stock.read_bytes()) == '7cb3bc1b3985de149b016e8d6732fa12085b5ddd4c905a8439e820f6fe3362ee'
        assert sha(args.installed.read_bytes()) == INSTALLED
        for path in [source,preferred,moved,upstream]:
            assert sha(path.read_bytes()) == expected['files'][path.name]['sha256']
        replay = subprocess.check_output([sys.executable,'-IS',HERE/'package.py',source,
                                          preferred,moved,upstream,args.provider])
        assert json.loads(replay) == expected
        os_cases(work,native,source,preferred,moved,args.provider)
        print('Verified four layouts, three OS payload controls and all 24 fresh package loads.')


if __name__ == '__main__':
    main()
