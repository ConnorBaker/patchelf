"""Check both real observers and distinguish permission to use the old slot."""
import argparse,json
from pathlib import Path
p=argparse.ArgumentParser()
p.add_argument("record",type=Path)
d=json.loads(p.parse_args().record.read_text())
expected={"different":(b"62/62",True),"extend-different":(b"5a/5a",True),"equal":(b"00/00",False),"adjacent":(b"00/00",False),"extend-equal":(b"00/00",False)}
assert d.keys()==expected.keys()
for key,(value,moved) in expected.items():
    r=d[key];assert r["edit"][0]==0 and r["source"][0]==r["target"][0]==0,key
    before,after=(bytes.fromhex(r[t][1]).splitlines() for t in ("source","target"))
    assert before[0]==after[0]==value,key
    assert before[-1].endswith(b"/ld-linux-aarch64.so.1"),key
    assert after[-1].endswith(b"\xffq" if key.startswith("extend") else b"\xff"),key
    assert (r["sourceInterpOffset"]!=r["targetInterpOffset"])==moved,key
print("Five requested kernel path, source payload, target file/memory and placement checks passed.")
