"""Check which already-loaded DSO can satisfy a client's unchanged DT_NEEDED."""
from pathlib import Path
import sys
import tempfile

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[6] / 'editor/tests'))
from comparison import library, run


def compare(work, tools):
    alias = 'libpatchelf-resident-identity.so'
    linked, first, second, client = [work/name for name in (alias, 'first.so', 'second.so', 'client.so')]
    library(linked, 'int resident_value(void) {return 37;}', '-Wl,-rpath,'+alias)
    library(client, 'extern int resident_value(void); int consume(void) {return resident_value();}',
            '-L'+str(work), '-l:'+alias)
    linked.rename(first)
    library(second, 'int resident_value(void) {return 73;}', '-Wl,-soname,'+alias)

    def loaded(order):
        code = ('import ctypes,sys; handles = [ctypes.CDLL(p, mode=ctypes.RTLD_LOCAL) for p in sys.argv[1:]]; '
                'print(handles[-1].consume())')
        return run([sys.executable, '-c', code, *order, client], cwd=work, ok=False)

    missing = loaded([first])
    assert missing.returncode and alias+': cannot open shared object file' in missing.stderr, missing
    previous = loaded([first, second])
    assert (previous.returncode, previous.stdout) == (0, '73\n')
    for tool in tools:
        output = work/'output.so'
        run([tool, '--set-soname', alias, '--output', output, first])
        assert run([tool, '--print-soname', output]).stdout == alias+'\n'
        assert run([tool, '--print-needed', client]).stdout == alias+'\n'
        for order, expected in [([output], 37), ([output, second], 37), ([second, output], 73)]:
            result = loaded(order)
            assert (result.returncode, result.stdout) == (0, f'{expected}\n'), result
            print(tool.name, *(f.name for f in order), expected)


if __name__ == '__main__':
    if len(sys.argv) != 3:
        raise SystemExit('usage: resident.py UPSTREAM LEAN')
    with tempfile.TemporaryDirectory() as temp:
        compare(Path(temp), [Path(t).resolve() for t in sys.argv[1:]])
