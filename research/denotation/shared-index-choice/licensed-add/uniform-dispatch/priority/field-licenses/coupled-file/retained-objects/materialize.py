"""Restore just the selected 32 moved-object research modules, authenticating each source."""
from pathlib import Path
import hashlib
import json
import runpy
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = next(p for p in HERE.parents if (p / 'research/current-plan.json').is_file())
HIST = ROOT / 'research/denotation/page-tail/soname/mixed/ordered-cuts/from-original/finish/materialize.py'


def materialize(dest: Path):
    sys.dont_write_bytecode = True
    sources = json.loads((HERE / 'source-hashes.json').read_bytes())
    dest.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix='elf-object-source-') as tmp:
        work = Path(tmp)
        runpy.run_path(str(HIST))['materialize'](work)
        subprocess.run(['patch', '--quiet', '-p0', '-i', HERE/'projection.patch'], cwd=work, check=True)
        for module, digest in sources.items():
            name = module + '.lean'
            source = HERE / name
            if not source.is_file():
                source = work / name
            assert hashlib.sha256(source.read_bytes()).hexdigest() == digest, name
            shutil.copyfile(source, dest / name)
    return sources


if __name__ == '__main__':
    materialize(Path(sys.argv[1]))
