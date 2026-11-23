"""Rebuild the executable source, then the two partial-evaluation comparisons."""
import argparse
from hashlib import sha256
import os
from pathlib import Path
import subprocess
import tempfile
import runpy

HERE = Path(__file__).resolve().parent
SRC = '10298194e63749b5b5d197b87b43b1e38c26295b'
DIGEST = 'abdb6ce248db3287480d717f258fa270b4d3c4bf46754e0b2fa9a69c4f760f70'


def frozen(path):
    return subprocess.check_output(['git', '-C', HERE, 'show', SRC + ':' + path])


def fixture(data):
    chunks = [data[i:i+64] for i in range(0, len(data), 64)]
    decls = [f'private def c{i} : List UInt8 := [{",".join(map(str, c))}]' for i,c in enumerate(chunks)]
    return '\n'.join(['import Editor.Interpreter', 'namespace PE', *decls,
        'def original : ByteArray := ⟨⟨' + ' ++ '.join(f'c{i}' for i in range(len(chunks))) + '⟩⟩', 'end PE', ''])


def replay(sdk, w, controls, native):
    env = dict(os.environ, PATH=str(sdk) + ':' + os.environ['PATH'], LEAN_PATH=str(w))
    def run(args, **kw):
        return subprocess.run(args, cwd=w, env=env, check=True, **kw)
    lean = [sdk/'lean', '-DwarningAsError=true', '-DmaxHeartbeats=200000']
    (w/'Editor').mkdir()
    for module in ['Header', 'StringPool', 'Section', 'Versions', 'Dynamic', 'Interpreter', 'Output', 'Stack', 'SearchPath']:
        name = 'Editor/' + module
        (w/(name+'.lean')).write_bytes(frozen('editor/' + name + '.lean'))
        run([*lean, '-o', name+'.olean', name+'.lean'])
    raw = frozen('tests/no-rpath-prebuild/no-rpath-i386')
    assert sha256(raw).hexdigest() == DIGEST
    if native is not None:
        assert sha256(native.read_bytes()).hexdigest() == '19d131f2c6fe680714cd17bff5c567dad9bad2585b31f5b1b39769657d2dc276'
        elf = runpy.run_path(str(HERE.parent/'armhf-interpreter-prefix/joint-placement/replay.py'))['Elf']
        (w/'original').write_bytes(raw)
        paths = ['/foo:/bar:/xxxxxxxxxxxxxxx', '/foo:/bar:/yyyyyyyyyyyyyyy', 'libc.so.6', 'xxxxxxxxx']
        for request, pool in zip(paths, [(8507,101),(8507,101),(548,74),(8507,84)], strict=True):
            interp = '/lib/ld-linux-aarch64.so.1'
            result = run([native, '--page-size', '4096', '--set-interpreter', interp, '--set-rpath', request,
                          '--output', 'published', 'original'], capture_output=True)
            assert result.stdout == result.stderr == b''
            data = (w/'published').read_bytes()
            file = elf(data)
            assert file.interp() == interp.encode() and file.strings() == (pool, [(29,request),(1,'libc.so.6')])
            print(request, len(data), pool, sha256(data).hexdigest(), flush=True)
    (w/'Fixture.lean').write_text(fixture(raw))
    for name in ['Goal','Symbolic']:
        (w/(name+'.lean')).write_bytes((HERE/(name+'.lean')).read_bytes())
    (w/'Main.lean').write_bytes(b'import Goal\n' + frozen('editor/Main.lean') + (HERE/'Main.proof').read_bytes())
    for name in ['Fixture','Goal','Symbolic','Main']:
        run([*lean, '-o', name+'.olean', name+'.lean'])
    for name in ['Symbolic','Main']:
        run([sdk/'leanchecker', '--fresh', name])
    (w/'Tree.lean').write_text(runpy.run_path(str(HERE/'tree.py'))['source'](raw))
    (w/'TreeWord.lean').write_bytes((HERE/'TreeWord.lean').read_bytes())
    for name in ['Tree','TreeWord']:
        run([*lean, '-o', name+'.olean', name+'.lean'])
    run([sdk/'leanchecker','--fresh','TreeWord'])
    if controls:
        for tactic in ['decide +kernel','cbv']:
            (w/'Attempt.lean').write_text('import Goal\nopen PE\nexample : observed path (request true) = true := by '+tactic+'\n')
            try:
                attempt = subprocess.run([sdk/'lean','-M','1500','Attempt.lean'],cwd=w,env=env,timeout=25)
                print(tactic, 'exit', attempt.returncode, flush=True)
            except subprocess.TimeoutExpired:
                print(tactic, 'timed out at 25 seconds', flush=True)


if __name__ == '__main__':
    args = argparse.ArgumentParser()
    args.add_argument('sdk', type=Path, help='Lean 4.29.1 bin directory')
    args.add_argument('--native', type=Path, help='Optional pinned compact binary for file/command controls')
    args.add_argument('--controls', action='store_true', help='also run the bounded full-term standard-kernel/CBV tests')
    config = args.parse_args()
    with tempfile.TemporaryDirectory(prefix='patchelf-pe-') as tmp:
        replay(config.sdk.resolve(), Path(tmp), config.controls, config.native.resolve() if config.native else None)
