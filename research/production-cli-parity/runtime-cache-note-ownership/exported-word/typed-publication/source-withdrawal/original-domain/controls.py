"""Replay from the original watched DSO and an already verified Lean import root."""
import argparse
import concurrent.futures
import hashlib
import json
import os
from pathlib import Path
import subprocess

p = argparse.ArgumentParser()
for name in ("sdk","src","lib","elf","out"):
    p.add_argument("--"+name,type=Path,required=True)
p.add_argument("--report", type=Path)
a = p.parse_args()
digest = lambda data: hashlib.sha256(data).hexdigest()
original = a.elf.read_bytes()
assert digest(original) == "c724a1194d8979fddfa730bccfe7bbef0ed96b5746d6d4cb3b2594f37a91c321"
live = "zl52kaadq4njc0qbbnpnvb9r15hyj25l"
old = "wm71mgcaygrmf7nh2fhxysdr5d8nd0m3"
P, Q = "/nix/store/"+live+"-x", "/nix/store/"+old+"-y"
sentinel = b"original destination\n"
a.out.mkdir(exist_ok=False, parents=True)
def run(case):
    mode,name = case
    source = bytearray(original)
    if name == "extra7": source[198040] = ord("7")
    if name == "duplicate": source[198040:198072] = old.encode()
    inputfile=a.out/(mode+"-"+name+".input")
    output=a.out/(mode+"-"+name+".output")
    inputfile.write_bytes(source)
    output.write_bytes(sentinel)
    req=P+":"+(Q if name=="recreate" else P)
    va={"unmapped":"4294967295","owner-window":"196620","descriptor-window":"196628"}.get(name,"196616")
    command=[a.sdk/"bin/lean","--run",a.src/"PublishMain.lean",mode,inputfile,req,va,old,live,"55",output]
    env={**os.environ,"LEAN_PATH":str(a.lib)}
    proc=subprocess.run(command,env=env,capture_output=True,text=True)
    image=output.read_bytes()
    accepted=name in ("original","extra7") or (name=="owner-window" and mode!="owner")
    assert (proc.returncode==0)==accepted,(case,proc.stderr)
    if accepted: assert image.count(live.encode())==2 and old.encode() not in image
    else: assert image==sentinel
    return dict(mode=mode,case=name,source=digest(source),output=digest(image),exit=proc.returncode,
                bytes=len(image),diagnostic=proc.stderr.strip(),old=image.count(old.encode()),live=image.count(live.encode()))
cases=[(m,n) for m in ("owner","withdraw","reclassify") for n in ("original","extra7","duplicate","recreate","unmapped","owner-window","descriptor-window")]
with concurrent.futures.ThreadPoolExecutor(3) as workers: rows=list(workers.map(run,cases))
expected=Path(__file__).with_name("controls.json")
if expected.exists(): assert rows==json.loads(expected.read_text())
if a.report: a.report.write_text(json.dumps(rows,indent=2)+"\n")
print(f"{len(rows)} controls passed")
