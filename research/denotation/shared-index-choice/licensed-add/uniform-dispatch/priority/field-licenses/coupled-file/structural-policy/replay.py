"""Replay the structural policy proof on a bound 2038804be VM and GNU original."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import gzip
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
OWN = ["RoleShape", "PolicyPlacement", "PolicyAlgebra", "StructuralPolicy", "PolicyCase", "PolicyAudit"]


def controls(stage, original):
    raw = original.read_bytes()
    u64 = lambda pos: struct.unpack_from("<Q", raw, pos)[0]
    sht = u64(40)
    dynamic, spare = sht + 9 * 64, sht + 13 * 64
    table = u64(dynamic + 24)
    assert u64(table + 7*16) == 3 and struct.unpack_from("<I", raw, dynamic + 4)[0] == 6
    files = {}
    for name, pos, fmt, value in [
        ("verdef-tag",table + 7*16,"Q",(0x6ffffffc,)),
        ("verdef-section",spare+4,"I",(0x6ffffffd,)),
        ("flags-16",table+7*16,"QQ",(0x6ffffffb,16)),
        ("flags-17",table+7*16,"QQ",(0x6ffffffb,17))]:
        data = bytearray(raw)
        struct.pack_into("<"+fmt, data, pos, *value)
        files[name] = data
    for mode in ["identical", "independent", "string-operand"]:
        data = bytearray(raw)
        data[spare+4:spare+64] = raw[dynamic+4:dynamic+64]
        if mode != "identical":
            data.extend(raw[table:table+u64(dynamic+32)])
            struct.pack_into("<QQ",data,spare+16,0,len(raw))
            if mode == "string-operand":
                struct.pack_into("<Q",data,len(raw)+11*16+8,0)
        files[f"alias-{mode}"] = data
    for name, data in files.items():
        (stage/name).write_bytes(data)
    return [stage / name for name in files]


def replay(stage,sdk,parents,inputs):
    upper = stage/"proof"
    upper.mkdir()
    paths = [upper,*parents]
    env = dict(os.environ,PATH=f"{sdk}:{os.environ['PATH']}",LEAN_PATH=os.pathsep.join(map(str,paths)))
    def run(*argv):
        return subprocess.check_output(argv,cwd=upper,env=env,text=True,stderr=subprocess.STDOUT)
    def sha(file): return sha256(file.read_bytes()).hexdigest()
    def module(n): return Path(*n.split("."))
    def resolve(n):
        return next((p/module(n)).with_suffix(".olean") for p in paths if (p/module(n)).with_suffix(".olean").exists())
    def imports(src):
        result = []
        for line in run(sdk/"lean","--deps",src).splitlines():
            obj = Path(line)
            for p in paths:
                if obj.is_relative_to(p):
                    n = ".".join(obj.relative_to(p).with_suffix("").parts)
                    assert obj == resolve(n), (n,obj)
                    result.append(n)
                    break
        return sorted(set(result))
    base = json.loads(gzip.decompress((HERE.parent/"bindings.json.gz").read_bytes()))["graph"]
    for n in OWN:
        f = upper/(n+".lean")
        shutil.copyfile(HERE/f.name,f)
        run(sdk/"lean","-DwarningAsError=true","-o",f.with_suffix(".olean"),f)
    live = {}
    def load(n):
        obj = resolve(n)
        src = obj.with_suffix(".lean")
        record = dict(sha256=sha(src), imports=imports(src), lines=len(src.read_text().splitlines()),
                      facets={ext:sha(obj.with_suffix(ext)) for ext in (base[n]["facets"] if n in base else [".olean"])})
        if n not in OWN:
            assert record["facets"]==base[n]["facets"] and record["sha256"]==base[n]["sha256"] and record["imports"]==sorted(base[n]["imports"]), n
        return n,record
    queue = set(OWN)
    with ThreadPoolExecutor(6) as jobs:
        while queue:
            found = dict(jobs.map(load,queue))
            live.update(found)
            queue = {d for r in found.values() for d in r["imports"]} - live.keys()
    run(sdk/"leanchecker","--fresh","StructuralPolicy")
    audit = run(sdk/"lean","-DwarningAsError=true","PolicyAudit.lean").strip()
    positive = [inputs/x for x in ["terminal-pht-file","object-135-2","object-136-1","object-144-1","object-135-3"]]
    made = controls(stage,positive[0])
    def compare(first,files):
        return run(sdk/"lean","-DwarningAsError=true","--run","PolicyCase.lean",*(["--first"] if first else []),*files).strip()
    return dict(graph=live,compiler=sha(sdk/"lean"),kernel=sha(sdk/"leanchecker"),audit=audit,
                source={p.name:sha(p) for p in positive+made},protected=compare(False,positive+made),
                first=compare(True,[positive[0],*made[4:]]))


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("sdk",type=Path)
    parser.add_argument("inputs",type=Path)
    parser.add_argument("prefix",type=Path,nargs="+",help="Source and facet search roots on the parent 2038804be graph")
    parser.add_argument("--record",action="store_true")
    args=parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="coupled-policy-") as tmp:
        data=replay(Path(tmp),args.sdk.resolve(),[p.resolve() for p in args.prefix],args.inputs.resolve())
    receipt=HERE/"bindings.json.gz"
    if args.record:
        receipt.write_bytes(gzip.compress((json.dumps(data,sort_keys=True)+"\n").encode(),mtime=0))
    else:
        assert data==json.loads(gzip.decompress(receipt.read_bytes()))
    print(f"{len(data['graph'])} bound modules; {data['audit']}")
