"""Strictly compile the actual value-action equations, then change only GNU chain layout or an auxiliary hash."""
import argparse
from pathlib import Path
import shutil
import struct
import subprocess

parser = argparse.ArgumentParser()
for arg in ["source","work","lean","lake"]:
    parser.add_argument("--"+arg, type=Path, required=True)
parser.add_argument("--proof", type=Path, default=Path("FactorAction.lean"),
                    help="proof file, relative to the evidence directory or absolute")
a = parser.parse_args()
stage = a.work.resolve()
stage.mkdir(exist_ok=False)
here = Path(__file__).resolve().parent
shutil.copy2(here / a.proof,stage/"FactorAction.lean")
shutil.copy2(here/"ReadAction.lean",stage/"ReadAction.lean")
source = bytearray(a.source.read_bytes())
def word(buf, offset, val):
    struct.pack_into("<I", buf, offset, val)
assert struct.unpack_from("<I",source,0x6fc8)[0] == 0x85a0
source[0x5600:0x5620] = source[0x55a0:0x55c0]
word(source,0x6fc8,0x8600)
alt = stage/"relocated"
wrong = stage/"relocated-aux-change"
alt.write_bytes(source)
source[0x5610] ^= 1
wrong.write_bytes(source)
base = a.source.resolve()
def lake(args):
    return subprocess.run([a.lake.resolve(),"env",*args], cwd=a.lean.resolve(), check=True,
                          capture_output=True,text=True).stdout
print(lake(["lean","--root", stage,"-DwarningAsError=true","-o",stage/"FactorAction.olean",stage/"FactorAction.lean"]),end="")
out = lake(["bash","-c",'export LEAN_PATH="$1:$LEAN_PATH"; exec lean --run "$1/ReadAction.lean" "$2" "$3" "$4"',
            "sh",stage,base,alt,wrong])
print(out,end="")
values = ["true","true","false"]
assert out.splitlines() == [f"source equality {v}, action equality {v}, requested change true, check source {v}" for v in values]
