"""Rebuild the whole affected checker for both formulations on one authenticated product."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import runpy
import shutil
import struct
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
parent = runpy.run_path(str(HERE.parent / "replay.py"))
expected = json.loads((HERE / "matched.json").read_bytes())


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def measured_roots(record):
    product = parent["BASE"]["facets"]
    rebound = {k:v for k,v in parent["BUILD"]["recompiled"].items() if k in product}
    graph = parent["BOOT"]["modules"] | rebound | parent["RECORD"]["modules"] | record["changed"]
    totals = {}
    for root in record["roots"]:
        seen = set()
        def visit(name):
            if name in seen:
                return
            seen.add(name)
            for dep in graph[name]["direct"]:
                visit(dep)
        visit(root)
        totals[root] = [len(seen), sum(graph[k]["physical"] for k in seen),
                        sum(len(graph[k]["direct"]) for k in seen)]
    return totals


def run(sdk, base, work, cases, prepared=False):
    if not prepared:
        base = parent["prepare"](work/"bound", sdk, base, True, ["FixedMeaning", "Cases"])
    graph = parent["RECORD"]["modules"]
    roots = list(expected["prior"]["roots"])
    assert sha(sdk/"lean") == expected["sdk"]["4.29.1"]
    assert sha(HERE.parent/"controls.json") == expected["controls"]["prior"]
    for key in ["prior", "direct", "wp"]:
        record = expected[key]
        assert measured_roots(record)==record["roots"]
        stage = work/key
        stage.mkdir()
        env = dict(os.environ, LEAN_PATH=str(stage), PATH=str(sdk)+os.pathsep+os.environ["PATH"])
        def command(*args):
            return subprocess.check_output(args, env=env, cwd=stage, text=True)
        def path(name):
            return Path(*name.split(".")).with_suffix(".lean")
        for name, original in parent["BASE"]["facets"].items():
            rel = path(name)
            facets = parent["BUILD"]["recompiled"].get(name, {}).get("facets", original)
            for ext, h in facets.items():
                f = (base/rel).with_suffix(ext)
                assert sha(f)==h,(name,ext)
                dest = (stage/rel).with_suffix(ext)
                dest.parent.mkdir(parents=True, exist_ok=True)
                dest.symlink_to(f)
        visited = set()
        order = []
        def materialize(name):
            if name in visited or name not in graph:
                return
            row = graph[name]
            for dep in row["direct"]:
                materialize(dep)
            rel = path(name)
            src = base/rel
            assert sha(src)==row["source"],name
            (stage/rel).parent.mkdir(parents=True,exist_ok=True)
            shutil.copyfile(src,stage/rel)
            for ext, h in row["facets"].items():
                f = src.with_suffix(ext)
                assert sha(f)==h,(name,ext)
                if name not in record["changed"]:
                    (stage/rel).with_suffix(ext).symlink_to(f)
            if name in record["changed"]:
                order.append(name)
            visited.add(name)
        materialize("Cases")
        assert set(order)==set(record["changed"])
        for patch in ({"prior":[], "direct":["direct.patch"], "wp":["direct.patch","wp.patch"]}[key]):
            command("patch","--quiet","-p0","-i",HERE/patch)
        for name in order:
            m=record["changed"][name]; rel=path(name)
            assert sha(stage/rel)==m["source"]
            assert len((stage/rel).read_bytes().splitlines())==m["physical"]
            deps=command(sdk/"lean","--deps",rel).splitlines()
            assert sorted({'.'.join(Path(d).relative_to(stage).with_suffix('').parts)
                           for d in deps if Path(d).is_relative_to(stage)})==m["direct"]
            out=command(sdk/"lean","-DwarningAsError=true","-o",rel.with_suffix(".olean"),rel)
            assert "sorryAx" not in out and sha((stage/rel).with_suffix(".olean"))==m["olean"]
        for name in ["RoleElection","SymbolShape",*roots]:
            command(sdk/"leanchecker",name)
        audit=command(sdk/"lean","-DwarningAsError=true",HERE/"Audit.lean").splitlines()
        assert audit==["RoleElection 25 checked","SymbolShape 20 checked"]
        imports=command(sdk/"lean","--run",HERE/"Imports.lean","RoleElection","FixedMeaning","Cases").splitlines()
        assert imports==record["imports"]
        if cases:
            sample=work/(key+"-files"); sample.mkdir()
            parent["controls"](sample,sdk,stage,"Cases")
            source=sample/"plain.so"
            assert sha(source)==expected["controls"]["input"]
            inputs=[source]
            for name, bad_link, bad_name in [("name",False,True),("link",True,False),("both",True,True),("unrecognized",False,False)]:
                b=bytearray(source.read_bytes())
                if bad_name: struct.pack_into("<Q",b,0xff10+8,2**64-1)
                if bad_link: struct.pack_into("<I",b,0x10050+6*64+40,12)
                if name=="unrecognized":b[:4]=bytes(4)
                out=sample/name; out.write_bytes(b); inputs.append(out)
            seen=command(sdk/"lean","-DwarningAsError=true","--run",HERE/"ReaderCases.lean",*inputs)
            assert hashlib.sha256(seen.encode()).hexdigest()==expected["reader"]["hash"]
        if key=="wp":
            negative=subprocess.run([sdk/"lean","-DwarningAsError=true",HERE/"MvcProbe.lean"],
                                    cwd=stage,env=env,capture_output=True,text=True)
            log=negative.stdout+negative.stderr
            assert negative.returncode and "timeout at `whnf`" in log and "200000" in log
        print(key,record["roots"],imports, flush=True)


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("sdk",type=Path);p.add_argument("base",type=Path)
    p.add_argument("--prepared",action="store_true",help="base includes the authenticated prior Cases research sources and facets")
    p.add_argument("--cases",action="store_true")
    p.add_argument("--modern",type=Path,help="exercise full universe-polymorphic rule on the 4.36.0-rc2 SDK bin")
    args=p.parse_args()
    with tempfile.TemporaryDirectory(prefix="role-trace-") as tmp:
        work=Path(tmp)
        run(args.sdk.resolve(),args.base.resolve(),work,args.cases,args.prepared)
        if args.modern:
            sdk=args.modern.resolve()
            assert sha(sdk/"lean")==expected["sdk"]["4.36.0-rc2"]
            shutil.copyfile(HERE/"ModernUniverse.lean",work/"ModernUniverse.lean")
            env=dict(os.environ,LEAN_PATH=str(work),PATH=str(sdk)+os.pathsep+os.environ["PATH"])
            subprocess.run([sdk/"lean","-DwarningAsError=true","-o","ModernUniverse.olean","ModernUniverse.lean"],cwd=work,env=env,check=True)
            subprocess.run([sdk/"leanchecker","ModernUniverse"],cwd=work,env=env,check=True)
