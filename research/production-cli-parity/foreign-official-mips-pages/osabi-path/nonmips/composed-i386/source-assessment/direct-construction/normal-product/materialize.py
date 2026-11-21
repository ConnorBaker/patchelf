#!/usr/bin/env python3
"""Extract the exact runnable normal-Lake product; never fetch or build implicitly."""
import argparse,subprocess,tarfile,io
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('--repo',type=Path,required=True);p.add_argument('--output',type=Path,required=True);a=p.parse_args()
commit='535516a28b8c4756952e2ddfd344398b72658708'
if a.output.exists() and any(a.output.iterdir()):raise SystemExit('output must be absent or empty')
a.output.mkdir(parents=True,exist_ok=True)
raw=subprocess.check_output(['git','-C',str(a.repo),'archive',commit,'lean','version'])
with tarfile.open(fileobj=io.BytesIO(raw)) as t:t.extractall(a.output,filter='data')
assert (a.output/'lean/Patchelf/Elf/SourceInsertion/ConstructedPath.lean').is_file()
print('product',commit);print('normal entry: cd',a.output/'lean','&& lake build')
