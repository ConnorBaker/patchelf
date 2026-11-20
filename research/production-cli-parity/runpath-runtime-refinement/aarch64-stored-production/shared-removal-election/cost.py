"""Measure tracked Lean sources and the real CLI's compiler import closure."""
import json
import subprocess
import sys
from pathlib import Path

def measure(home):
    home = Path(home).resolve()
    project = home / 'lean'
    all_files = subprocess.check_output(['git','-C',home,'ls-files','--','lean/*.lean'],text=True).splitlines()
    setup = json.loads((project/'.lake/build/ir/Patchelf/Main.setup.json').read_text())
    names = sorted({setup['name'], *setup['importArts']})
    def counts(files):
        lines = [line for path in files for line in path.read_text().splitlines()]
        return dict(files=len(files), physical=len(lines), nonblank=sum(bool(l.strip()) for l in lines))
    cli = [project/Path(*n.split('.')).with_suffix('.lean') for n in names]
    return dict(revision=subprocess.check_output(['git','-C',home,'rev-parse','HEAD'],text=True).strip(),
                tracked=counts([home/f for f in all_files]),cli=counts([p for p in cli if p.exists()]))
print(json.dumps(list(map(measure,sys.argv[1:])),indent=2))
