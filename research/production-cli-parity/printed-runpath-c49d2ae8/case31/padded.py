"""Run after object-cause.py on the same SDK, c49d2ae8 CLI, and work directory."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import struct
import subprocess

p = argparse.ArgumentParser(description=__doc__)
for key in ("editor", "lean", "work", "output"):
    p.add_argument(key, type=Path)
a = p.parse_args()
a.output.mkdir(exist_ok=False)
here = Path(__file__).resolve().parent
request = json.loads((here/"observed.json").read_text())["operand"]
source = a.work/"size-201.elf"
original = source.read_bytes()
data = bytearray((a.work/"size-201-previous").read_bytes())
# Positions checked against the fixture's ELF64 headers in object-cause.py.
pos, sh, ph = 65072, 0x108c0+5*64+32, 64+2*56+32
old, = struct.unpack_from("<Q",original,pos)
chosen, = struct.unpack_from("<Q",data,pos)
assert (old, chosen)==(228,468)
new = old + ((chosen-old+255)//256)*256
pad = new-chosen
end, mem = struct.unpack_from("<QQ",data,ph)
assert end==mem==0xb5c and not any(data[end:end+pad])
assert struct.unpack_from("<Q",data,sh)==(chosen,)
struct.pack_into("<Q",data,pos,new)
struct.pack_into("<Q",data,sh,new)
struct.pack_into("<QQ",data,ph,end+pad,mem+pad)
assert original[64872:65073] == data[64872:65073]
out = a.output.resolve()/"witness"
out.write_bytes(data)
out.chmod(0o755)
check = subprocess.check_output([a.lean,"--run",here/"CheckPair.lean",source,out,request],text=True).strip()
run = subprocess.check_output([out],env={**os.environ,"LD_LIBRARY_PATH":str(a.work.resolve())})
seen = subprocess.check_output([a.editor,"--print-rpath",out],text=True).rstrip("\n")
repeat = a.output/"repeat"
subprocess.run([a.editor,"--set-rpath",request,"--output",repeat,out],check=True)
assert check == "accepted" and run==b"42" and seen==request and repeat.read_bytes()==data
print(json.dumps(dict(initial=old,prior=chosen,chosen=new,padding=pad,preserved=201,
                      source=sha256(original).hexdigest(),witness=sha256(data).hexdigest(),
                      check=check,program=run.decode(),printed=seen,repeat_equal=True),indent=2))
