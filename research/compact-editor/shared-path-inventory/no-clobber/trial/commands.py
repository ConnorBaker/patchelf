"""Compare ordinary file publication and independent fixed-offset reads in fresh processes."""
from pathlib import Path
import subprocess
import os
import struct
import sys
import tempfile

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import replay as base
from comparison import sections


def move_to_spare(file):
    b = bytearray(file.read_bytes())
    sh, stride, rows = sections(b)
    names = rows[struct.unpack_from('<H', b, 62)[0]][4]
    i = next(i for i, r in enumerate(rows) if b.startswith(b'.interp\0', names+r[0]))
    dyn = next(r for r in rows if r[1] == 6)
    pos = next(q+16 for q in range(dyn[4], dyn[4]+dyn[5], 16) if struct.unpack_from('<Q', b, q)[0] == 0)
    assert pos+16 <= dyn[4]+dyn[5]
    va = dyn[3]+pos-dyn[4]
    struct.pack_into('<QQ', b, sh+i*stride+16, va, pos)
    phoff, = struct.unpack_from('<Q', b, 32)
    step, count = struct.unpack_from('<HH', b, 54)
    ph = next(q for q in range(phoff, phoff+step*count, step) if struct.unpack_from('<I', b, q)[0] == 3)
    struct.pack_into('<QQQ', b, ph+8, pos, va, va)
    b[pos:pos+8] = base.INTERP
    file.write_bytes(b)


def cases(d, cxx, selected, trial):
    src = d/'package.so'
    offsets = base.build(src)
    original = src.read_bytes()
    flag = '--no-clobber-old-sections'
    old = base.SONAME, base.PATH, base.INTERP
    assert base.guest(src, offsets) == (old, 1)
    # Only RUNPATH retirement changes this non-active fixed source location.
    X = b'X'*11+b'\0'
    tests = [
        (['--set-interpreter', '/new/ld'], old),
        (['--set-interpreter', base.LONG], old),
        (['--set-interpreter', '/old/ld'], old),
        (['--set-rpath', '/q'], (old[0], b'/q\0'+b'X'*8+b'\0', old[2])),
        (['--set-rpath', base.LONG], (old[0], X, old[2])),
        (['--set-soname', base.LONG_SO], old),
        (['--remove-rpath'], old),
        (['--no-sort', '--set-interpreter', '/new/ld', '--set-rpath', base.LONG], (old[0], X, old[2])),
        (['--set-soname', base.LONG_SO, '--set-interpreter', base.LONG, '--remove-rpath'], old),
    ]
    for args, fixed in tests:
        for tool, flags in [(selected, []), (trial, []), (cxx, [flag]), (trial, [flag])]:
            output = d/'out.so'
            bare = None
            for printing in [[], ['--print-interpreter']]:
                output.write_bytes(b'keep')
                res = subprocess.run([tool, *flags, *printing, *args, '--output', output, src], capture_output=True)
                assert (res.returncode, res.stdout, res.stderr) == (0, b'/old/ld\n' if printing else b'', b''), (args, res)
                if bare is None:
                    bare = output.read_bytes()
                assert output.read_bytes() == bare
            for opt, query in [('--set-interpreter','--print-interpreter'),('--set-rpath','--print-rpath'),('--set-soname','--print-soname')]:
                if opt in args:
                    assert subprocess.check_output([tool, query, output]) == args[args.index(opt)+1].encode()+b'\n'
            if '--remove-rpath' in args:
                assert subprocess.check_output([tool,'--print-rpath',output]) == b'\n'
            value, status = base.guest(output, offsets)
            if flags:
                assert value == fixed and status == 1, (tool, args, value, fixed)
            elif tool == selected:
                baseline = bare
            else:
                assert bare == baseline
        print('matched original and fresh file readings:', ' '.join(x if len(x)<40 else x[:12]+'…' for x in args))
    for tool in [cxx, trial]:
        res = subprocess.run([tool, flag, '--print-interpreter', src], capture_output=True, check=True)
        assert (res.stdout, res.stderr) == (b'/old/ld\n', b'')
    assert original == src.read_bytes()
    # The first dormant DYNAMIC row is an alternative storage of the old interpreter.
    # Its actual pread reader remains invoked by the original and the C++ file below.
    aliased = d/'dormant.so'
    places = base.build(aliased, arrange=move_to_spare)
    assert base.guest(aliased, places) == (old, 1)
    before = aliased.read_bytes()
    for extra in [[], ['--add-debug-tag']]:
        for tool in [cxx, trial, selected]:
            out = d/'aliased-result.so'
            out.write_bytes(b'unchanged')
            args = [] if tool == selected else [flag]
            r = subprocess.run([tool, *args, '--set-interpreter', '/new/ld', *extra, '--output', out, aliased], capture_output=True)
            if tool == cxx:
                assert not r.returncode and base.guest(out, places) == (old, 1)
                assert subprocess.check_output([tool,'--print-interpreter',out]) == b'/new/ld\n'
            else:
                assert r.returncode == 1 and b'uninspected interpreter memory readers' in r.stderr
                assert out.read_bytes() == b'unchanged'
    assert aliased.read_bytes() == before
    print('spare-DYNAMIC original offsets:', *places, 'C++ retained all three, both Lean commands refused; output sentinel retained')

    leading = d/'first-needed.so'
    first, _, _ = base.build(leading, first_needed=True)
    def read_entry(f):
        v, status = subprocess.check_output([sys.executable, '-c', base.GUEST, f], text=True).split()
        return bytes.fromhex(v)[:13], int(status)
    old, status = read_entry(leading)
    assert old[0] == 1 and status == 1
    for args, tag in [(['--set-soname', '/old/search'],14), (['--add-debug-tag'],21),
                      (['--no-default-lib'],0x6ffffffb), (['--add-needed','libm.so.6'],1)]:
        for tool, flags in [(cxx, [flag]), (trial,[flag]), (selected,[])]:
            out = d/'new-tag.so'
            subprocess.run([tool, *flags, *args, '--output', out, leading], check=True)
            pos = next(r for r in sections(out.read_bytes())[2] if r[1] == 6)[4]
            observed, status = read_entry(out)
            inserted, operand = struct.unpack_from('<QQ',out.read_bytes(),pos)
            assert inserted == tag, (args,inserted)
            if tag == 21: assert operand == 0
            if tag == 0x6ffffffb: assert operand & 2048
            if args[0] == '--set-soname':
                assert subprocess.check_output([tool,'--print-soname',out]) == b'/old/search\n'
            if args[0] == '--add-needed':
                assert b'libm.so.6' in subprocess.check_output([tool,'--print-needed',out]).splitlines()
            if tool == cxx:
                assert pos != first and observed == old and status == 1
            else:
                assert pos == first and observed != old and status == 0
            if args[0] != '--add-needed':
                repeat = d/'repeat.so'
                subprocess.run([tool, *flags, *args, '--output', repeat, out], check=True)
                assert repeat.read_bytes() == out.read_bytes() and read_entry(repeat) == (observed,status)
            print('original tag and operand at',first,old.hex(),args[0],
                  'upstream-keep' if tool == cxx else ('trial-keep' if flags else 'lean-bare'),
                  'active origin', pos, 'fixed bytes',observed.hex(), 'package status', status)

    def enroll(f):
        b = bytearray(f.read_bytes())
        rows = sections(b)[2]
        owner = next(i for i, r in enumerate(rows) if r[1] == 6)
        for sym in [r for r in rows if r[1] in [2, 11]]:
            names = rows[sym[6]][4]
            record, = [i for i in range(sym[4],sym[4]+sym[5],sym[9]) if
                       b.startswith(b'retained_first\0', names + struct.unpack_from('<I', b, i)[0])]
            struct.pack_into('<HQQ',b,record+6,owner,rows[owner][3],13)
        f.write_bytes(b)
    registered = d/'retained-first.so'
    base.build(registered, registered=True, first_needed=True, arrange=enroll)
    expected = read_entry(registered)
    assert expected[1] == 1
    refused = d/'refused.so'
    refused.write_bytes(b'kept')
    run = subprocess.run([trial, flag,'--set-soname','/old/search','--output',refused,registered],capture_output=True)
    assert run.returncode == 1 and b'retained reader' in run.stderr and refused.read_bytes() == b'kept', run
    print('original declared first entry: normal SONAME refused:', run.stderr.decode().strip())
    for source in [leading, registered]:
        out = d/'supplied.so'
        subprocess.run(['lean','--run',Path(__file__).with_name('TerminalSoname.lean'),source,out],
                       check=True, env=dict(os.environ,LEAN_PATH=str(trial.parents[1]/'lib/lean')))
        assert subprocess.check_output([trial, '--print-soname',out]) == b'/old/search\n'
        assert read_entry(source) == read_entry(out) and read_entry(out)[1] == 1
        print(source.name,'supplied terminal SONAME: true fixed source reading, package status 1')

if __name__ == '__main__':
    tools = [Path(p).resolve() for p in sys.argv[1:]]
    with tempfile.TemporaryDirectory(prefix='no-clobber-cli-') as work:
        cases(Path(work), *tools)
