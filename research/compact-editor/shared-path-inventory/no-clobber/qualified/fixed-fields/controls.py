"""Run the pinned C++, predecessor and trial on private GNU libraries and a stack-reading PIE."""
import hashlib
import os
from pathlib import Path
import runpy
import shutil
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
REPO = next(p for p in HERE.parents if (p / 'editor/Editor/Stack.lean').exists())
flag = '--no-clobber-old-sections'
old = '$ORIGIN/old'
new = '$ORIGIN/new:' + 'abcdefghijklmnopqrstuvwxyzabcdefghij'
stamp = 123456789
env = {k: v for k, v in os.environ.items() if not k.startswith('LD_') and k != 'PATCHELF_DEBUG'}


def run(*args, **kwargs):
    return subprocess.run(args, capture_output=True, env=env, **kwargs)


def require(*args, **kwargs):
    return run(*args, check=True, **kwargs).stdout


def setup(d):
    for name, val in [('old', 17), ('new', 29)]:
        (d/name).mkdir()
        require('cc', '-nostdlib', '-shared', '-fPIC', '-Wl,-soname,libselected.so', '-x', 'c', '-',
                '-o', d/name/'libselected.so', input=f'int value(void) {{return {val};}}'.encode())
    require('cc', '-nostdlib', '-shared', '-fPIC', '-Wl,-rpath,'+old+',--version-script,'+str(HERE/'version.map'),
            '-L'+str(d/'old'), HERE/'so.c', '-lselected', '-o', d/'libapi.so')
    require('cc', HERE/'probe.c', '-ldl', '-o', d/'probe')
    require('cc', '-Wl,-z,execstack', HERE/'app.c', '-o', d/'app')


def observe_sections(data):
    assert data[4:6] == bytes([2, 1])
    start = struct.unpack_from('<Q', data, 40)[0]
    stride, count, ix = struct.unpack_from('<HHH', data, 58)
    rows = [struct.unpack_from('<IIQQQQIIQQ', data, start+i*stride) for i in range(count)]
    names = data[rows[ix][4]:rows[ix][4]+rows[ix][5]]
    return {names[s[0]:names.index(0,s[0])].decode():slice(s[4], s[4]+s[5]) for s in rows}


def controls(cpp, predecessor, trial, d):
    setup(d)
    source, app, out = d/'libapi.so', d/'app', d/'out'
    original, pie = source.read_bytes(), app.read_bytes()
    areas, appareas = observe_sections(original), observe_sections(pie)
    libz = Path('/lib/aarch64-linux-gnu/libz.so.1')
    installed = libz.read_bytes()
    def api(path):
        return require(d/'probe', path, cwd='/').strip()
    assert api(source) == b'17 17' and require(app) == b'X\n'
    rows = runpy.run_path(str(REPO/'editor/tests/stack.py'))['rows']
    table = rows(pie)
    stack = next(row for row in table if row[2] == 0x6474e551)
    early = next(row for row in table if row[2] == 4 and row[0] < stack[0])
    assert pie[stack[3]] & 1
    interp = require(cpp, '--print-interpreter', app).decode().strip()
    for role, tool in [('upstream', cpp), ('previous', predecessor), ('candidate', trial)]:
        print(role, hashlib.sha256(tool.read_bytes()).hexdigest(), flush=True)
        suppressed = run(tool, flag, '--clear-execstack', '--print-execstack', '--output', out, app)
        assert (suppressed.returncode, suppressed.stdout, out.read_bytes()) == (0, b'execstack: X\n', pie)
        for title, src, opts, prints in [
            ('harden', app, ['--clear-execstack'], b''),
            ('harden-and-move-interpreter', app, ['--print-interpreter', '--set-interpreter', '/'+interp, '--clear-execstack'], (interp+'\n').encode()),
            ('change-version', source, ['--clear-symbol-version','api'], b''),
            ('change-version-and-move-both-names', source, ['--print-interpreter','--set-interpreter','/new/ld','--print-rpath',
                                         '--set-rpath',new,'--clear-symbol-version','api'], b'/old/ld\n$ORIGIN/old\n'),
            ('installed-libz', libz, ['--clear-symbol-version','inflateReset2'], b'')]:
            out.write_bytes(b'sentinel')
            r = run(tool, flag, *opts,'--output',out,src)
            assert r.stdout == prints and bool(r.returncode) == (role == 'previous'), (role,title,r)
            if r.returncode:
                assert out.read_bytes() == b'sentinel'
                continue
            data = out.read_bytes()
            if title.startswith('harden'):
                assert require(tool,'--print-execstack',out) == b'execstack: -\n' and require(out) == b'-\n'
                if title == 'harden':
                    assert data == pie[:stack[3]] + bytes([pie[stack[3]] & ~1]) + pie[stack[3]+1:]
                else:
                    assert require(tool,'--print-interpreter',out) == ('/'+interp+'\n').encode()
                    control = d/'interp-only'
                    require(tool,flag,'--set-interpreter','/'+interp,'--output',control,app)
                    assert data[appareas['.interp']] == control.read_bytes()[appareas['.interp']]
                    retained = data[appareas['.interp']] == pie[appareas['.interp']]
                    if role == 'candidate':
                        assert retained
                    print('original interpreter at fixed PIE offset', retained)
            elif title == 'installed-libz':
                ids = [i for i,(u,v) in enumerate(zip(installed,data)) if u != v]
                ver = observe_sections(installed)['.gnu.version']
                assert len(data) == len(installed) and len(ids) == 1 and ids[0] in range(ver.start,ver.stop)
                assert 'inflateReset2@@' not in require('readelf','--dyn-syms','--wide',out).decode()
            elif title == 'change-version':
                ids = [i for i,(u,v) in enumerate(zip(original,data)) if u != v]
                assert len(data) == len(original) and len(ids) == 1 and ids[0] in range(areas['.gnu.version'].start, areas['.gnu.version'].stop)
                assert api(out) == b'17 -1'
            else:
                assert api(out) == b'29 -1' and require(tool,'--print-rpath',out) == (new+'\n').encode()
                assert require(tool,'--print-interpreter',out) == b'/new/ld\n'
                control = d/'names-only'
                require(tool, flag, *opts[:-2], '--output', control, src)
                assert api(control) == b'29 29'
                for n in ['.dynstr','.interp']:
                    assert data[areas[n]] == control.read_bytes()[areas[n]]
                assert data[areas['.interp']] == b'/old/ld\0'
            print(title, 'ok')
        # Leave every byte of string and version content as linked. Extend both source
        # string-table size declarations through the following independent version table.
        aliasing = bytearray(original)
        pool = areas['.dynstr']
        pool = slice(pool.start,areas['.gnu.version'].stop)
        size = pool.stop - pool.start
        sd = struct.unpack_from('<Q', aliasing,40)[0]
        width, count = struct.unpack_from('<HH',aliasing,58)
        entry = next(p for p in range(sd,sd+width*count,width)
                     if struct.unpack_from('<Q',aliasing,p+24)[0] == pool.start)
        struct.pack_into('<Q',aliasing,entry+32,size)
        dynamic = areas['.dynamic']
        tag = next(i for i in range(dynamic.start,dynamic.stop,16) if struct.unpack_from('<Q',aliasing,i)[0] == 10)
        struct.pack_into('<Q',aliasing,tag+8,size)
        sibling = d/'overlap.so'
        sibling.write_bytes(aliasing)
        assert api(sibling) == b'17 17'
        out.write_bytes(b'sentinel')
        r = run(tool,flag,'--print-rpath','--set-rpath',new,'--clear-symbol-version','api','--output',out,sibling)
        assert r.stdout == ((old+'\n').encode() if role == 'upstream' else b'')
        if role == 'upstream':
            assert not r.returncode and api(out) == b'29 -1'
            ctrl = d/'path-only'
            require(tool,flag,'--set-rpath',new,'--output',ctrl,sibling)
            a, b = ctrl.read_bytes()[pool], out.read_bytes()[pool]
            delta = [(pool.start+i,u,v) for i,(u,v) in enumerate(zip(a,b)) if u != v]
            assert len(delta) == 1 and delta[0][1:] == (2,1)
            print('overlapping original pool changed on clear', delta)
        else:
            assert r.returncode and b'overlapping ELF owners' in r.stderr and out.read_bytes() == b'sentinel'
            print('overlapping original pool refused during path election')
        # Processing a hard link follows the first write. A no-change clear still rewrites it.
        copy, alias = d/'twice', d/'hardlink'
        shutil.copyfile(source,copy)
        if alias.exists():
            alias.unlink()
        os.link(copy,alias)
        cmds = [tool,flag,'--print-rpath','--set-rpath',new,'--clear-symbol-version','api']
        r = run(*cmds,copy,alias)
        if role == 'previous':
            assert r.returncode and r.stdout == (old+'\n').encode() and copy.read_bytes() == original
        else:
            assert not r.returncode and r.stdout == (old+'\n'+new+'\n').encode() and api(alias) == b'29 -1'
            os.utime(copy, ns=(stamp,stamp))
            content = copy.read_bytes()
            require(*cmds,alias)
            assert copy.read_bytes() == content and copy.stat().st_mtime_ns != stamp
        print('same inode twice', r.returncode, r.stdout.decode().splitlines())
        # Earlier first marker already has the desired bit. Linux reads the last marker, which still requests X.
        duplicate = bytearray(pie)
        struct.pack_into('<I', duplicate, early[0], 0x6474e551)
        duplicate[early[3]] &= ~1
        special = d/'two-markers'
        special.write_bytes(duplicate)
        special.chmod(0o755)
        assert require(special) == b'X\n' and require(tool,'--print-execstack',special) == b'execstack: -\n'
        out.write_bytes(b'sentinel')
        r = run(tool, flag,'--clear-execstack','--output',out,special)
        if role == 'upstream':
            assert not r.returncode and out.read_bytes() == duplicate and require(out) == b'X\n'
        else:
            assert r.returncode and out.read_bytes() == b'sentinel'
            if role == 'candidate':
                require(tool,'--clear-execstack','--output',out,special)
                assert require(out) == b'-\n'
        print('different final stack marker', r.returncode)
        spare = bytearray(pie)
        spare[stack[0]:stack[0]+stack[1]] = bytes(stack[1])
        special.write_bytes(spare)
        r = run(tool, flag, '--clear-execstack', '--output', out, special)
        assert bool(r.returncode) == (role == 'previous')
        if not r.returncode:
            assert require(tool,'--print-execstack',out) == b'execstack: -\n' and require(out) == b'-\n'
            counts = (len(table),len(rows(out.read_bytes())))
            if role == 'candidate':
                assert counts[0] == counts[1]
            else:
                assert counts[1] > counts[0]
            print('spare header program counts', counts)
        print('spare header', r.returncode)
        if role == 'candidate':
            out.write_bytes(b'sentinel')
            for more in [['--add-debug-tag'], ['--replace-needed', 'libselected.so', 'libdifferent.so']]:
                r = run(tool,flag,'--print-rpath','--clear-symbol-version','api',*more,'--output',out,source)
                assert r.returncode and r.stdout == (old+'\n').encode() and out.read_bytes() == b'sentinel'
            print('changed DEBUG/dependency alongside version clear both refused')
    assert libz.read_bytes() == installed and source.read_bytes() == original and app.read_bytes() == pie


if __name__ == '__main__':
    with tempfile.TemporaryDirectory(prefix='patchelf-fields-controls-') as work:
        controls(*(Path(s).resolve() for s in sys.argv[1:]),Path(work))
