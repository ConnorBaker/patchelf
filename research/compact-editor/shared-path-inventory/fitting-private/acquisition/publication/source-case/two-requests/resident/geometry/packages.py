"""Run the selected native and independent GNU/glibc consumers on five original DSOs."""
import os
import subprocess as sp
import sys
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from build import OLD, NEW, inspect, package, values, watch

def run(root, exe, qualify):
    root.mkdir(); old = root / 'before'; old.mkdir()
    path = package(old, True, 'unsigned char watched=127;\n')
    dirname = path.decode().removeprefix('$ORIGIN/')
    sp.run(['cc', '-fuse-ld=bfd', '-fPIC', '-shared', '-nostdlib',
            '-Wl,--build-id=none,--enable-new-dtags,-z,max-page-size=4096', '-Wl,-rpath,' + path.decode(),
            'client.c', '-L' + dirname, '-l:prefix-libvalue.so', '-o', 'relayout.so'], cwd=old, check=True)
    sp.run(['strip', '--strip-all', '-o', 'stripped.so', 'relayout.so'], cwd=old, check=True)
    for name, lane in [('high', 1), ('low', 0)]:
        (old / (name + '.so')).write_bytes(watch((old / 'source.so').read_bytes(), lane))
    p = root / 'moved'; old.rename(p)
    files = [p / (n + '.so') for n in ['source', 'relayout', 'stripped', 'high', 'low']]
    qualify(files)
    assert len({f.stat().st_size for f in files}) == 3
    for src in files:
        out = p / (src.stem + '.edited'); out.write_bytes(b'sentinel')
        pred = Path(str(src) + '.prediction')
        report = sp.run([exe, '--replace-needed', OLD, NEW, '--output', out, src], capture_output=True)
        orig = values(src)
        if src.stem == 'low':
            assert report.returncode == 1 and out.read_bytes() == b'sentinel'
            assert report.stderr == b'patchelf: name assignment changes observed storage\n'
            assert orig == (17, 53) and values(pred) == (43, 60)
            print(src.name, 'refused; forced prediction', orig, values(pred))
            continue
        assert report.returncode == 0 and not report.stdout and out.read_bytes() == pred.read_bytes(), report.stderr
        assert inspect(src)[1] == (path, OLD, OLD) and inspect(out)[1] == (path, NEW, NEW)
        assert orig[0] == 17 and values(out) == (43, orig[1])
        with_print = p / (src.stem + '.printed')
        both = sp.run([exe, '--print-rpath', '--print-needed', '--replace-needed', OLD, NEW,
                       '--output', with_print, src], capture_output=True)
        assert both.returncode == 0 and both.stdout == path + b'\n' + OLD + b'\n'
        assert with_print.read_bytes() == out.read_bytes()
        print(src.name, orig, values(out))
    provider = p / dirname / NEW.decode()
    provider.rename(provider.with_name('withdrawn'))
    check = sp.run([sys.executable, '-c', 'import ctypes,sys;ctypes.CDLL(sys.argv[1])',
                    p / 'stripped.edited'], capture_output=True,
                   env={k: v for k, v in os.environ.items() if k not in ['LD_LIBRARY_PATH', 'LD_AUDIT', 'LD_PRELOAD']})
    assert check.returncode and NEW + b': cannot open shared object file' in check.stderr
