"""Replay ordered results and the one-byte version-definition counterexample on the same inputs."""
import argparse
import hashlib
import json
import os
import subprocess
from pathlib import Path

p = argparse.ArgumentParser(description=__doc__)
for k in ("sdk", "imports", "sources", "routes", "guest", "sysroot", "qemu", "out"):
    p.add_argument("--" + k, type=Path, required=True)
a = p.parse_args()
out = a.out.resolve()
out.mkdir(exist_ok=False,parents=True)
env = {**os.environ, "LEAN_PATH":str(a.imports.resolve())}
lean = a.sdk.resolve() / "bin/lean"
routes = a.routes.resolve()
guest = a.guest.resolve()

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def query(src, dst, name, version, before="old.so", after="V2"):
    run = subprocess.run([lean,"--run",a.sources.resolve()/"QueryMain.lean",src,dst,name,
                          str(version),before,after],env=env,capture_output=True,text=True,check=True)
    return run.stdout.strip().splitlines()

def invoke(path, version):
    r = subprocess.run([a.qemu.resolve(),"-L",a.sysroot.resolve(),"-E","LD_LIBRARY_PATH="+str(guest),
                        guest/"driver",path,"answer",version],capture_output=True,text=True,timeout=10)
    return r.returncode

rows = []
for case in ("ordered-sysv","same-implementation","sysv-select","gnu-select","unversioned-sysv"):
    name = "agmuAVEC" if case=="gnu-select" else "answer"
    for writer in ("old","candidate"):
        if case=="unversioned-sysv" and writer=="candidate":
            continue
        src, dst = routes/(case+".so"), routes/(case+"-"+writer+".so")
        src_hash, dst_hash = sha(src),sha(dst)
        for version in (14,31):
            res = query(src,dst,name,version)
            assert len(res)==3
            before, after, check = res
            if writer=="candidate":
                assert before.split("=",1)[1]==after.split("=",1)[1] and check=="check=ok"
            else:
                assert check=="check=error runtime symbol lookup routes changed"
            if version==14 and case=="ordered-sysv":
                assert "(14, 4096)" in before
                assert ("(31, 4102)" if writer=="old" else "(14, 4096)") in after
            if version==14 and case=="same-implementation" and writer=="old":
                assert "(14, 4096)" in before and "(31, 4096)" in after
            if version==14 and case in ("gnu-select","sysv-select") and writer=="old":
                assert "some (some" in before and "some none" in after
            if case=="unversioned-sysv":
                assert "[none, none]" in before
            rows.append({"case":case,"writer":writer,"name":name,"index":version,"source":src_hash,
                         "target":dst_hash,"observations":res})
        assert sha(src)==src_hash and sha(dst)==dst_hash

src = routes/"ordered-sysv.so"
changed = out/"changed-definition-hash.so"
buf = bytearray(src.read_bytes())
assert int.from_bytes(buf[0x1ec:0x1f0],"little")==0x591
buf[0x1ec] ^= 1
changed.write_bytes(buf)
assert sha(changed)=="6d7ef328a293f937e9f56899560b966aad0a4e7a139c024a6e8ec2021754b3de"
same = query(src,changed,"answer",14,"old.so","old.so")
assert same[2]=="check=ok" and "(14, 4096)" in same[0] and "(14, 4096)" in same[1]
native = [[invoke(path,v) for v in ("V1","V2")] for path in (src,changed)]
assert native == [[35,92],[92,92]]
(out/"controls.json").write_text(json.dumps({"ordered":rows,"counterexample":{
    "source":sha(src),"target":sha(changed),"offset":0x1ec,"original_hash":0x591,
    "modified_hash":0x590,"projected":same,"guest_V1_V2":native}},indent=2)+"\n")
