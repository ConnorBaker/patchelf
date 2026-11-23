"""Exercise powerpc32 linkage using a frozen editor and the original file action."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess
import tempfile
from ordered import ordered_cases

INTERP = '/lib/ld-linux-aarch64.so.1'
RUNPATH = '/foo:/bar:/xxxxxxxxxxxxxxx'
REQUEST = ['--set-interpreter', INTERP, '--set-rpath', RUNPATH]
EXEC_SHA = 'c4ae586ca7affad8a6d665c6d9f12964f0e72276955ba76759193e3a8531d5a2'
PIE_SHA = '568f2ca54f06695973ec6114ba29a05e753eb28a663d5c3b5cdc344d3a27c303'


def sha(data):
    return hashlib.sha256(data).hexdigest()


def word(b, off):
    return struct.unpack_from('>I', b, off)[0]


def words(b, off, *ns):
    struct.pack_into('>' + 'I' * len(ns), b, off, *ns)


def cases(original, pie):
    assert sha(original) == EXEC_SHA and sha(pie) == PIE_SHA
    yield 'secure', original, True
    yield 'classic-pie', pie, False
    pt = word(original, 28)
    rows = range(pt, pt+8*32, 32)
    stack = next(i for i in rows if word(original, i) == 0x6474e551)
    load = next(i for i in rows if word(original, i) == 1)
    dynamic = range(0x71c,0x7f4,8)
    ptr = next(i for i in dynamic if word(original, i) == 0x70000000)
    b = bytearray(original)
    words(b, stack+12, 0x1001071c)
    words(b, load+24, 7)
    words(b, ptr+4, 0x10000000 + stack+12)
    words(b, 0x33c, 0x3c801000,0x80a4001c,0x7c842a14,0x80640000+stack-pt+16,
          0x2c030000,0x38600000,0x41820008,0x38600001,0x38000001,0x44000002)
    yield 'pht-destination', b, False
    for name, glob in [('absent', False),('glob-only', True)]:
        b = bytearray(original)
        removed = {3,2,20,23,0x70000000}.union([] if glob else [7,8,9])
        active = []
        for i in dynamic:
            tag,v = struct.unpack_from('>II', b, i)
            if tag == 0:
                break
            if tag not in removed:
                active.append((tag,12 if tag == 8 and glob else v))
        b[0x71c:0x7f4] = b''.join(struct.pack('>II',*r) for r in active).ljust(0xd8,b'\0')
        for j in range(word(b,32),word(b,32)+40*40,40):
            if word(b,j+4) == 4 and (not glob or word(b,j+16) == 0x2a0):
                words(b,j+4,1)
        words(b,0x33c,0x38600025,0x38000001,0x44000002)
        yield name,b,True
    b = bytearray(original)
    for i in dynamic:
        if word(b,i) in (2,8):
            words(b,i+4,0)
    for i in range(word(b,32),word(b,32)+40*40,40):
        if word(b,i+4) == 4:
            words(b,i+20,0)
    words(b,0x33c,0x3c801001,0x80a407fc,0x2c050000,0x38600025,
          0x41820008,0x38600026,0x38000001,0x44000002)
    yield 'empty-linked', b.copy(), True
    terminal = next(i for i in dynamic if word(b,i) == 0)
    words(b,terminal,0x70000001,0)
    yield 'empty-opt', b, True
    for name, anchor, valid in [('prelinked',word(original,0x804),True),
            ('bad-prelink',0x10000134,False)]:
        b = bytearray(original)
        words(b,0x7fc,anchor)
        words(b,0x804,0x100005f8,0x100005f4,0x100005f0)
        yield name,b,valid
    for name, off, value in [
            ('unknown-relocation', 0x298, 0x2ff),
            ('unlicensed-addend', 0x29c, 4),
            ('wrong-jump-destination', 0x2a0, 0x100107fc),
            ('non-code-stub', 0x808, 0x10000134)]:
        b = bytearray(original)
        words(b, off, value)
        yield name, b, False
    b = bytearray(original)
    # Detect the loader's write to GOT[1], which has no r_offset in either table.
    entry = word(b, 24) - 0x10000000
    words(b, entry, 0x3c801001, 0x806407fc, 0x2c030000, 0x38600000,
          0x41820008, 0x38600001, 0x38000001, 0x44000002)
    yield 'implicit-got', b, True
    b = bytearray(original)
    # Secure glink falls through the per-slot NOPs to 0x600. Branch from there
    # into the separate executable .fini; exit using the low e_phoff byte.
    words(b, 0x600, 0x48000040)
    words(b, 0x640, 0x3c801000, 0x8864001f, 0x38000001, 0x44000002)
    yield 'branch-unregistered', b.copy(), True
    tab = next(x for x in range(word(b, 32), word(b, 32) + 40*40, 40) if word(b, x+4) == 2)
    row = word(b, tab+16) + 16*38
    assert b[row+12] == 1 and word(b, row+8) == 0
    words(b, row+4, 0x1000001f, 1)
    struct.pack_into('>H', b, row+14, 0xfff1)
    yield 'branch-registered', b, True


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    for key in ['editor', 'baseline', 'upstream', 'qemu', 'ld', 'libc', 'fixtures']:
        ap.add_argument('--'+key, type=Path, required=True)
    ap.add_argument('--ablation', type=Path)
    ap.add_argument('--order-blind', type=Path)
    a = ap.parse_args()
    def run(cmd):
        return subprocess.run(cmd, capture_output=True, env={**os.environ, 'LC_ALL':'C'}, timeout=40)
    def checked(cmd):
        p = run(cmd)
        assert p.returncode == 0, (cmd, p.stderr)
        return p.stdout.decode().strip()
    with tempfile.TemporaryDirectory(prefix='ppc-observations-') as d:
        w = Path(d)
        g = w/'guest'
        (g/'lib').mkdir(parents=True)
        (g/'foo').mkdir()
        shutil.copyfile(a.libc, g/'foo/libc.so.6')
        shutil.copyfile(a.ld, g/'lib/ld.so.1')
        (g/'lib/ld.so.1').chmod(0o755)
        (g/INTERP[1:]).symlink_to('ld.so.1')
        def calls(path, located):
            args = [a.qemu, '-L', g]
            if located:
                args += ['-E', 'LD_LIBRARY_PATH=/foo']
            ret = []
            for binding in ['lazy', 'eager']:
                p = run(args + (['-E','LD_BIND_NOW=1'] if binding=='eager' else []) + [path])
                ret.append([p.returncode, p.stdout.decode().strip()])
            return ret
        rows = {}
        orig = (a.fixtures/'no-rpath-powerpc').read_bytes()
        pie = (a.fixtures/'no-rpath-pie-powerpc').read_bytes()
        for name, b, want in cases(orig, pie):
            inp, dest = w/'input', w/'output'
            inp.write_bytes(b)
            inp.chmod(0o755)
            args = ([] if name == 'classic-pie' else ['--page-size','4096']) + REQUEST
            def edit(editor):
                dest.write_bytes(b'sentinel')
                dest.chmod(0o755)
                p = run([editor, *args, '--output', dest, inp])
                if p.returncode:
                    assert dest.read_bytes() == b'sentinel'
                return p
            row = {'source': sha(b)}
            if name in ('absent','glob-only','empty-linked','empty-opt'):
                args = REQUEST[:2]
                p = edit(a.baseline)
                assert (p.returncode == 0) == (name != 'glob-only')
                if p.returncode == 0:
                    row['old_guest'] = calls(dest, True)
                row['original_guest'] = calls(inp, True)
            if name == 'pht-destination':
                row['original_guest'] = calls(inp, True)
                assert row['original_guest'] == [[1,''],[0,'']]
                if a.ablation:
                    assert edit(a.ablation).returncode == 0
                    row['ablated_guest'] = calls(dest, False)
                    assert row['ablated_guest'] == [[0,''],[0,'']]
            if name in ('secure', 'classic-pie'):
                p = edit(a.baseline)
                assert p.returncode != 0
                row['baseline'] = p.stderr.decode().strip()
                p = edit(a.upstream)
                assert p.returncode == 0, p.stderr
                row['upstream'] = sha(dest.read_bytes())
                if name == 'secure':
                    row['upstream_guest'] = calls(dest, False)
                    row['original_default'] = calls(inp, False)
                else:
                    table = checked(['readelf','-lW',dest])
                    assert [l.split()[2] for l in table.splitlines() if l.lstrip().startswith('PHDR ')] == ['0x00000034']
                    assert all(l.split()[-1] == '0x10000' for l in table.splitlines() if l.lstrip().startswith('LOAD '))
            if name in ('secure','prelinked','implicit-got','branch-unregistered','branch-registered'):
                row['original_guest'] = calls(inp, True)
            p = edit(a.editor)
            assert (p.returncode == 0) == want, (name, p.stderr)
            if want:
                out = dest.read_bytes()
                row['output'] = sha(out)
                row['pht'] = word(out, 28)
                row['readback'] = [checked([a.upstream, key, dest]) for key in
                                   ['--print-interpreter','--print-rpath','--print-needed']]
                setter = name in ('absent','glob-only','empty-linked','empty-opt')
                assert row['readback'] == [INTERP, '' if setter else RUNPATH, 'libc.so.6']
                row['output_guest'] = calls(dest, setter)
                if setter:
                    expected = [[38 if name.startswith('empty-') else 37,''],[37,'']]
                    assert row['original_guest'] == row['output_guest'] == expected
                    if name != 'glob-only':
                        assert row['old_guest'] == row['output_guest']
            else:
                row['refusal'] = p.stderr.decode().strip()
            rows[name] = row
        hello = [[0,'Hello world'],[0,'Hello world']]
        assert rows['secure']['original_guest'] == rows['secure']['output_guest'] == hello
        assert [r[0] for r in rows['secure']['original_default']] == [127,127]
        assert [r[0] for r in rows['secure']['upstream_guest']] == [255,255]
        assert rows['prelinked']['original_guest'] == rows['prelinked']['output_guest'] == hello
        assert rows['implicit-got']['original_guest'] == rows['implicit-got']['output_guest'] == [[1,''],[0,'']]
        assert rows['branch-unregistered']['original_guest'] == [[52,''],[52,'']]
        assert rows['branch-unregistered']['output_guest'] == [[0,''],[0,'']]
        assert rows['branch-registered']['original_guest'] == rows['branch-registered']['output_guest'] == [[52,''],[52,'']]
        provider, chained, control = ordered_cases(orig, a.libc.read_bytes())
        (g/'foo/libc.so.6').write_bytes(provider)
        args = REQUEST[:2]
        for name, b, result in [('chain',chained,0),('control',control,5)]:
            inp.write_bytes(b)
            row = {'source': sha(b), 'original_guest': calls(inp, True)}
            assert row['original_guest'] == [[result,''],[result,'']]
            if a.order_blind:
                assert edit(a.order_blind).returncode == 0
                row['ablated_guest'] = calls(dest, True)
                assert row['ablated_guest'] == [[5,''],[5,'']]
            res = edit(a.editor)
            if name == 'chain':
                assert res.returncode != 0
                row['refusal'] = res.stderr.decode().strip()
            else:
                assert res.returncode == 0
                row['output'] = sha(dest.read_bytes())
                row['output_guest'] = calls(dest, True)
                assert row['output_guest'] == row['original_guest']
            rows[name] = row
        print(json.dumps(rows, indent=2))
if __name__=='__main__':
    main()
