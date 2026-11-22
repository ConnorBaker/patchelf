"""Take three warm runFlags clock samples per process in forward and reverse candidate order."""
import argparse
import json
import os
import re
import runpy
import subprocess
import tempfile
from pathlib import Path

here=Path(__file__).resolve().parent
cases=runpy.run_path(str(here/'cases.py'))
ap=argparse.ArgumentParser(description=__doc__)
ap.add_argument('lean',type=Path);ap.add_argument('original',type=Path)
ap.add_argument('tiers',nargs='+',help='name=normal-product-directory')
a=ap.parse_args()
tiers=[(k,str(Path(v).resolve())) for k,v in (x.split('=',1) for x in a.tiers)]
src=a.original.read_bytes()
result={}
with tempfile.TemporaryDirectory(prefix='elf-add-clock-') as d:
    d=Path(d);inp=d/'source';out=d/'dest'
    for label,b in [('load_offset',src),('dynamic_filesz',cases['BASE']['move'](src,208)),('payload_watch',cases['payload_watch'](src))]:
        inp.write_bytes(b)
        by_tier=result[label]={}
        for k,t in tiers+list(reversed(tiers)):
            p=subprocess.run([a.lean,'--run',here.parents[3]/'Time.lean',inp,out,'x','3'],env=os.environ|{'LEAN_PATH':t},text=True,capture_output=True,check=True)
            vals=[list(map(int,v)) for v in re.findall(r'\((\d+), (\d+)\)',p.stdout)]
            assert len(vals)==3,p.stdout
            by_tier.setdefault(k,[]).extend(vals)
print(json.dumps(result,indent=2))
