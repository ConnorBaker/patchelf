"""Run native readers against duplicate SONAMEs and a subscribed DT_NULL operand."""
import json
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from cases import dynamic, enroll, guest, inputs, sections

DT_NULL, DT_SONAME, DT_RUNPATH, DT_POSFLAG_1 = 0, 14, 29, 0x6FFFFDFD


def command(*args):
    return subprocess.run(args, capture_output=True)


def duplicate_names(work, tools):
    library = work / 'lib.so'
    subprocess.run(
        ['cc', '-fPIC', '-shared', '-Wl,--spare-dynamic-tags=8,-soname,libfirst.so,-rpath,liblate.so',
         '-x', 'c', '-', '-o', library], input=b'int answer(void){return 73;}', check=True)
    original = library.read_bytes()
    table, rows = dynamic(original)
    first = next(value for tag, value in rows if tag == DT_SONAME)
    other = next(value for tag, value in rows if tag == DT_RUNPATH)
    stop = table[4] + 16 * (len(rows) - 1)
    output = work / 'out.so'
    records = []
    for label, index, expected_print in [('equal', first, b'libfirst.so\n'), ('distinct', other, b'liblate.so\n'),
                                         ('late-empty', 0, b'')]:
        data = bytearray(original)
        struct.pack_into('<4Q', data, stop, DT_SONAME, index, DT_NULL, 133)
        library.write_bytes(data)
        outcomes = {}
        for role, tool in tools.items():
            copies = []
            for flags, stdout in [([], b''), (['--print-soname'], expected_print)]:
                result = command(tool, *flags, '--set-soname', 'libanswer.so', '--output', output, library)
                assert (result.returncode, result.stdout, result.stderr) == (0, stdout, b''), (role, label, result)
                copies.append(output.read_bytes())
            after = copies[-1]
            assert copies[0] == after
            check = command(tool, '--print-soname', output)
            assert (check.returncode, check.stdout, check.stderr) == (0, b'libanswer.so\n', b'')
            dynamic_section, rows = dynamic(after)
            pool = sections(after)[2][dynamic_section[6]]
            strings = after[pool[4]:pool[4] + pool[5]]
            names = [strings[value:].split(b'\0', 1)[0].decode() for tag, value in rows if tag == DT_SONAME]
            assert names == ['libfirst.so', 'libanswer.so']
            invoke = 'import ctypes, sys; print(ctypes.CDLL(sys.argv[1]).answer())'
            assert subprocess.check_output([sys.executable, '-c', invoke, output]) == b'73\n'
            outcomes[role] = after
            records.append([label, role, expected_print.decode(), check.stdout.decode(), names])
        assert outcomes['prior'] == outcomes['new']
        assert library.read_bytes() == data
    return records


def positional(path):
    enroll(path, 'first')
    data = bytearray(path.read_bytes())
    table, rows = dynamic(data)
    pos = table[4] + 16 * (len(rows) - 1)
    assert pos + 48 <= table[4] + table[5]
    struct.pack_into('<4Q', data, pos, DT_POSFLAG_1, 0, DT_NULL, 133)
    path.write_bytes(data)


def terminal_operand(path, agrees):
    data = bytearray(path.read_bytes())
    table, rows = dynamic(data)
    offset = (len(rows) - 1) * 16 + 8
    name_index = next(value for tag, value in rows if tag == DT_RUNPATH)
    struct.pack_into('<Q', data, table[4] + offset, name_index if agrees else 133)
    entries = sections(data)[2]
    for symbols in (row for row in entries if row[1] in (2, 11)):
        names = entries[symbols[6]][4]
        matches = [at for at in range(symbols[4], symbols[4] + symbols[5], symbols[9])
                   if data.startswith(b'retained_first\0', names + struct.unpack_from('<I', data, at)[0])]
        at, = matches
        struct.pack_into('<HQQ', data, at + 6, entries.index(table), table[3] + offset, 8)
    path.write_bytes(data)


def live_operand(path):
    invocation = 'import ctypes as c, sys; print(c.c_uint64.in_dll(c.CDLL(sys.argv[1]), "retained_first").value)'
    return int(subprocess.check_output([sys.executable, '-c', invocation, path]))


def edit(tool, library, destination):
    destination.write_bytes(b'prior')
    destination.chmod(0o640)
    result = command(tool, '--print-soname', '--set-soname', '/old/search', '--output', destination, library)
    assert result.stdout == b''
    if result.returncode:
        assert result.returncode == 1 and result.stderr
        assert destination.read_bytes() == b'prior' and destination.stat().st_mode & 0o777 == 0o640
    else:
        assert result.stderr == b''
        assert subprocess.check_output([tool, '--print-soname', destination]) == b'/old/search\n'
    return result


def retained_rows(work, tools):
    lib, out = work / 'registered.so', work / 'result.so'
    inputs.build(lib, registered=True, first_needed=True, arrange=positional)
    assert guest(lib)[1] == 1
    records = []
    for role in ('prior', 'new'):
        result = edit(tools[role], lib, out)
        assert result.stderr == b'patchelf: DYNAMIC prefix changes a retained reader\n'
        records.append(['trailing-posflag', role, result.returncode, result.stderr.decode().strip()])
    for agrees in [False, True]:
        inputs.build(lib, registered=True, first_needed=True, arrange=lambda path: terminal_operand(path, agrees))
        before = live_operand(lib)
        requested_index = next(value for tag, value in dynamic(lib.read_bytes())[1] if tag == DT_RUNPATH)
        assert (before == requested_index) == agrees
        for role, tool in tools.items():
            result = edit(tool, lib, out)
            assert (result.returncode == 0) == (role == 'cpp' or (role == 'new' and agrees))
            after = live_operand(out) if result.returncode == 0 else None
            if role == 'new' and agrees:
                assert after == before
            records.append(['terminal-operand-' + ('equal' if agrees else 'different'), role,
                            result.returncode, before, after, result.stderr.decode().strip()])
        assert live_operand(lib) == before
    return records


if __name__ == '__main__':
    tools = dict(zip(('cpp', 'prior', 'new'), map(Path.resolve, map(Path, sys.argv[1:])), strict=True))
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        print(json.dumps(duplicate_names(work, tools) + retained_rows(work, tools), indent=2))
