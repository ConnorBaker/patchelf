"""Verify all 326 shared bindings and the previously registered finite command controls."""
import argparse, gzip, json, subprocess as sp, sys, tempfile
from pathlib import Path

p=argparse.ArgumentParser(description=__doc__)
p.add_argument('--repo',type=Path,required=True)
p.add_argument('--product-lean',type=Path,required=True,help='source and .lake artifacts of the bound c326 build')
p.add_argument('--native-bindings',type=Path,required=True)
p.add_argument('--sdk-bin',type=Path,required=True)
a=p.parse_args();repo=a.repo.resolve();sdk=a.sdk_bin.resolve();here=Path(__file__).resolve().parent
with tempfile.TemporaryDirectory(prefix='cache-commands-c326-')as tmp:
    d=Path(tmp)
    sp.run([sys.executable,here/'sources.py',repo,d],check=True)
    (d/'original.elf').write_bytes(sp.check_output(['git','-C',repo,'show','2b4b49d3:tests/no-rpath-prebuild/no-rpath-i386']))
    sp.run([sys.executable,here/'verify.py',d,a.product_lean.resolve(),a.native_bindings.resolve(),sdk],check=True)
    assert json.load(gzip.open(d/'bindings.json.gz'))==json.load(gzip.open(here/'bindings.json.gz'))
    for family in ['mips','bare','i386']:
        sp.run([sys.executable,d/'previous/controls.py',repo,d,sdk,family],check=True)
