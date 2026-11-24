"""Compare the ordered Lean footprint and normal pathname command across the four inputs and eight neighbors."""
import argparse
import gzip
import hashlib
import os
from pathlib import Path
import runpy
import struct
import subprocess
import tempfile

here = Path(__file__).resolve().parent
repo = here.parents[3]
elf = runpy.run_path(str(here.parents[1]/'foreign-path-inventory/active-storage/replay.py'))['ELF']
p = argparse.ArgumentParser(description=__doc__)
p.add_argument('--library', type=Path, required=True, action='append')
p.add_argument('--editor', type=Path, action='append', default=[])
args = p.parse_args()
with tempfile.TemporaryDirectory() as tmp:
    w = Path(tmp)
    names = ['mips','mipsel','ppc','reloc-source']
    for name in names:
        if name == 'reloc-source':
            raw = gzip.decompress((repo/'research/production-cli-parity/foreign-official-mips-pages/version-filename-origin/source.gz').read_bytes())
        else:
            upstream = 'powerpc' if name == 'ppc' else name
            raw = subprocess.check_output(['git','-C',repo,'show','2b4b49d36:tests/no-rpath-prebuild/no-rpath-'+upstream])
        (w/name).write_bytes(raw)
        e = elf(raw)
        text = e.named['.text']
        at = e.sh + e.ss.index(text)*e.se + 8
        for suffix,mask in [('data-text',4),('nonalloc-text',2)]:
            out = bytearray(raw)
            struct.pack_into(e.order+'I',out,at,text[2]&~mask)
            (w/(name+'-'+suffix)).write_bytes(out)
    files = names + [str(f.name) for pat in ('*-data-text','*-nonalloc-text') for f in sorted(w.glob(pat))]
    for library in args.library:
        trace = subprocess.check_output(['lean','--run', here/'Trace.lean',*files], cwd=w,
                                       env=dict(os.environ,LEAN_PATH=str(library.resolve())))
        expected = '72924549b8d398a0fed7b13974bc3ae91232df458d6c605fe62b0dc3f1e2551a'
        assert hashlib.sha256(trace).hexdigest() == expected, trace
        print('Ordered ranges and destinations agree on all twelve inputs.', flush=True)
    def observations(editor):
        rows = []
        for name in files:
            path = '$ORIGIN/libs' if name.startswith('reloc-source') else '/foo:/bar:/xxxxxxxxxxxxxxx'
            out = w/'dest'
            out.write_bytes(b'sentinel')
            r = subprocess.run([editor.resolve(),'--print-rpath','--set-rpath',path,'--output',out,name],cwd=w,capture_output=True)
            rejected = name.endswith('nonalloc-text') or name == 'ppc-data-text'
            assert (r.returncode != 0) == rejected, (name,r)
            if rejected:
                assert out.read_bytes() == b'sentinel' and r.stderr == b'patchelf: uninspected pool placement readers\n'
            else:
                assert subprocess.check_output([editor.resolve(),'--print-rpath',out]) == path.encode()+b'\n'
            rows.append((r.returncode,r.stdout,r.stderr,hashlib.sha256(out.read_bytes()).hexdigest()))
        return rows
    if args.editor:
        before = observations(args.editor[0])
        for editor in args.editor[1:]:
            assert observations(editor) == before
        print('Public status, stdout, stderr, destination bytes and successful path readings agree.')
