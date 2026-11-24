"""Independent byte, ELF, argv and loaded-object checks on the GNU package."""
import os
import runpy
import subprocess
import sys


def check(work, library, native, layout):
    elf = runpy.run_path(str(layout))['ELF']
    source = library.read_bytes()
    original = elf(source)
    pool = original.body('.dynstr')
    names = sorted({pool[i:].split(bytes([0]), 1)[0] for i in range(len(pool))} - {b''})
    rows = original.rows(original.body('.dynamic'))
    position = original.named['.dynamic'][4] + 16 * len(rows)
    output = work / 'normal.elf'
    printed = work / 'printed.elf'
    probe = ("import ctypes,sys; l=ctypes.CDLL(sys.argv[1]);"
             "print(ctypes.c_ubyte.in_dll(l,'flag_byte').value,l.package_value())")
    def invoke(*args):
        return subprocess.check_output([native, *args])
    for path in names:
        args = ['--set-rpath', os.fsdecode(path)]
        assert invoke(*args, '--output', output, library) == b''
        assert invoke('--print-rpath', *args, '--output', printed, library) == b'\n'
        actual = output.read_bytes()
        assert actual == printed.read_bytes()
        result = elf(actual)
        assert result.rows(result.body('.dynamic')) == rows + [(29, pool.index(path+bytes([0])))]
        assert result.body('.dynstr') == pool
        assert actual[:position] == source[:position] and actual[position+32:] == source[position+32:]
        assert actual[position+16:position+32] == source[position:position+16]
        assert invoke('--print-rpath', output) == path+b'\n'
        assert invoke('--print-soname', output) == b'/foo\n'
        assert subprocess.check_output([sys.executable, '-c', probe, output]) == b'14 37\n'
    assert len(names) == 83
    assert b'/not-stored' + bytes([0]) not in pool
    assert invoke('--set-rpath', '/not-stored','--output',output,library) == b''
    assert invoke('--print-rpath', output) == b'/not-stored\n'
    print(f'{len(names)} ordinary edits × bare/printed, {len(names)} native dlopen/dlsym results, missing-spelling control admitted')
