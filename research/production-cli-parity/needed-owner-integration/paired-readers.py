"""Compare one-step provider substitution under two independently elected ELF string tables."""
import argparse
import ast
import hashlib
import json
import os
from pathlib import Path
import struct
import subprocess

p = argparse.ArgumentParser(description=__doc__)
for k in ("exe", "fixture", "oracle", "out"):
    p.add_argument("--" + k, type=Path, required=True)
a = p.parse_args()
a.out.mkdir(exist_ok=False)
sha = lambda data: hashlib.sha256(data).hexdigest()
root = a.fixture.resolve()
oracle = a.oracle.read_bytes()
assert sha(oracle) == "b61fba090d8180793e1004d2d59abb92d2dcf0e123e40e93a4762f75b8d294f6"
ns = {"struct": struct}
nodes = [v for v in ast.parse(oracle).body if isinstance(v, ast.FunctionDef) and v.name in ("inspect","u16","u64")]
exec(compile(ast.Module(nodes, []), "pinned ELF inspector", "exec"), ns)
def observe(raw):
    obs, _, _, _ = ns["inspect"](raw)
    return {k: obs[k] for k in ("needed", "section", "runtime", "unknown")}
def name_view(rows, request):
    return [(request.get(r["filename"],r["filename"]),r["revision"],r["aux"]) for r in rows]
def run(exe, *args, env=None):
    return subprocess.run([exe,*args], capture_output=True, env=env, timeout=60)
cases = [
    ("original", "original-consumer", [("libalpha.so","libbeta.so"),("libbeta.so","libalpha.so")], "exchanged"),
    ("unknown-tag", "opaque-tag", [("libalpha.so","libbeta.so"),("libbeta.so","libalpha.so")], "exchanged"),
    ("separate-pools", "split-consumer", [("libalpha.so","alpha.so")], "suffix"),
    ("different-meanings", "divergent-consumer", [("libalpha.so","alpha.so"),("libzebra.so","zebra.so")], "suffix"),
]
results = []
for label, src_name, pairs, world in cases:
    src = root / src_name
    original = src.read_bytes()
    before = observe(original)
    if label == "unknown-tag":
        assert before["unknown"], "the retained numeric observation needs an actual source row"
    for mode, opts in [("replace", []), ("set-path-and-replace", ["--set-rpath", "$ORIGIN/candidate"]), ("osabi-and-replace", ["--set-os-abi","FreeBSD"])]:
        out = a.out / (label + "-" + mode)
        sentinel = b"unwritten destination"
        out.write_bytes(sentinel)
        cmd = opts + [x for pair in pairs for x in ("--replace-needed",*pair)]
        res = run(a.exe, *cmd, "--output", out, src)
        assert src.read_bytes() == original
        row = dict(case=label,mode=mode,options=cmd,source_sha256=sha(original),status=res.returncode)
        payload = out.read_bytes()
        if res.returncode:
            row.update(sentinel_preserved=(payload == sentinel),diagnostic=res.stderr.decode(errors="replace").replace(str(out),"$OUTPUT").replace(str(src),"$INPUT"))
        else:
            obs = observe(payload); mapping = dict(pairs)
            row.update(output_sha256=sha(payload), needed=obs["needed"],runtime_owners=[x["filename"] for x in obs["runtime"]],section_owners=[x["filename"] for x in obs["section"]])
            row["meaning"] = {k: name_view(obs[k],{}) == name_view(before[k],mapping) for k in ("runtime","section")}
            row["meaning"]["needed"] = obs["needed"] == [mapping.get(n,n) for n in before["needed"]]
            row["meaning"]["unknown"] = obs["unknown"] == before["unknown"]
            if mode=="set-path-and-replace":
                read=run(a.exe,"--print-rpath",out)
                row["meaning"]["path"]=read.returncode==0 and read.stdout==b"$ORIGIN/candidate\n"
            if mode=="osabi-and-replace": row["meaning"]["osabi"]=payload[7]==9
            if all(row["meaning"].values()):
                out.chmod(0o755)
                row["native_world"]=world
                row["native_exit"]=run(out,env={"PATH":os.defpath,"LC_ALL":"C","LD_BIND_NOW":"1","LD_LIBRARY_PATH":str(root/world)}).returncode
        results.append(row)
report={"source_receipt":sha((root/"receipt.json").read_bytes()),"oracle":sha(oracle),"executable":sha(a.exe.read_bytes()),"cases":results}
(a.out/"report.json").write_text(json.dumps(report,indent=2)+"\n")
