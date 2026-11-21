"""Require public FORCE success and read the mixed 2 MiB export from its emitted DSO."""
from pathlib import Path
import gzip
import hashlib
import json
import os
import re
import runpy
import stat
import struct
import subprocess
import sys
import tempfile

coverage, fixtures, editor, report = map(lambda s:Path(s).resolve(), sys.argv[1:])
os.environ['PATCHELF_BIN'] = str(editor)
case = runpy.run_path(str(fixtures/'split-bss.py'))
split = gzip.decompress((fixtures/'split-bss.so.gz').read_bytes())
assert hashlib.sha256(split).hexdigest() == '8aedfcc896274bbe6d1bcabbccdbfaf94aa4fa9e90fb05e01c4a9c4cfd719525'
word, = [pos for pos,h in case['loads'](split) if h[5] == 0 and h[6] == case['LENGTH']//2]
mixed = bytearray(split)
struct.pack_into('<Q',mixed,word+32,4)
branch = coverage/'pool-one-write/loaded-image'
prior = json.loads((branch/'zero-boundaries/native-86f63c64f/public.json').read_text())['cases']['file-prefix']
assert hashlib.sha256(mixed).hexdigest() == prior['sourceSHA']
before = prior['runs']['sentinel']
assert before['corrected']['exit'] == 1 and before['corrected']['sentinel']
with tempfile.TemporaryDirectory(prefix='required-mixed-') as t:
    d = Path(t)
    src = d/'original.so'
    out = d/'result.so'
    src.write_bytes(mixed)
    case['check_object'](src,b'\x7fELF')
    out.write_bytes(b'destination sentinel')
    out.chmod(0o640)
    p = subprocess.run([editor,'--force-rpath','--set-rpath',case['REQUEST'],'--output',out,src],capture_output=True,text=True)
    assert p.returncode == 0,(p.returncode,p.stderr)
    assert src.read_bytes() == mixed
    case['check_object'](out,b'\x7fELF')
    paths = re.findall(r'\((RPATH|RUNPATH)\).*?\[(.*?)\]',subprocess.check_output(['readelf','-Wd',out],text=True))
    assert paths == [('RPATH',case['REQUEST'])]
    loaded = json.loads(subprocess.check_output([sys.executable,'-I','-S',branch/'native-split-zero/replay.py','--guest',out]))
    same = before['upstream']['guest']
    assert loaded['array_len'] == case['LENGTH'] and loaded['array_sha256'] == same['array_sha256']
    assert loaded['getter_samples'] == [0,0,127,0]
    final = hashlib.sha256(out.read_bytes()).hexdigest()
    data = dict(sourceSHA=prior['sourceSHA'],oldExit=1,exit=p.returncode,stdout=p.stdout,stderr=p.stderr,
                mode=stat.S_IMODE(out.stat().st_mode),paths=paths,outputSHA=final,upstreamSHA=before['upstream']['sha'],
                sameUpstreamBytes=final==before['upstream']['sha'],guest=loaded)
report.write_text(json.dumps(data,indent=2)+'\n')
