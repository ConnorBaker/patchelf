"""Check the actual framed-file option and its default byte validator on a bound product."""
import argparse
import gzip
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import sys
import tarfile
import tempfile

here = Path(__file__).resolve().parent
common = runpy.run_path(str(here.parent / "replay.py"))
base = common["base"]
prior7 = base["winner"] / "declared-validity-validator-reuse/product-7a3a11569/proof-transport"
from_archive = base["research"] / "production-cli-parity/runtime-path-stop/version-symbol-association/recorded-files.tar.gz"
derive = base["research"] / "production-cli-parity/installed-nix-version-needs/new-spelling/runtime-version-offsets/sources.py"


page = derive.parent / "fitted-slot/mode/page.py"


def fixture(work):
    original = work / "base"
    with tarfile.open(from_archive) as archive:
        for name in ["source.so", "old/libhiapi.so", "new/libhiapi.so"]:
            out = original / name
            out.parent.mkdir(parents=True, exist_ok=True)
            out.write_bytes(archive.extractfile(name).read())
    generated = work / "generated"
    subprocess.run([sys.executable, derive, original, generated], check=True, stdout=subprocess.PIPE)
    nominal = work / "nominal"
    subprocess.run([sys.executable,page,generated / "agreed-11.so",nominal],check=True)
    data = bytearray(nominal.read_bytes())
    assert data[0x26000] == 0
    data[0x26000] = 171
    framed = work / "framed-source"
    framed.write_bytes(data + b"\x13\x37")
    return framed


def run(sdk, product, variant, record):
    candidate = variant == "7a"
    ledger = prior7.parent / "main.json.gz" if candidate else base["native"]
    pre = json.load(gzip.open(prior7 / "bindings.json.gz"))["records"] if candidate else json.load(
        gzip.open(base["winner"] / "original-holes-validity/599-bindings.json.gz"))
    digest = base["digest"]
    with tempfile.TemporaryDirectory(prefix="framed-file-") as tmp:
        work = Path(tmp)
        stage = work / "upper"
        stage.mkdir()
        env = os.environ | {"PATH":str(sdk) + ":" + os.environ["PATH"], "LEAN_PATH":f"{stage}:{product}"}
        def checked(*cmd):
            return subprocess.check_output(cmd, cwd=stage, env=env, text=True)
        modules = {"FiniteTyped":base["prior"], "WireValidation":base["prior"],
                   "DecodedFrame":common["decoded"].parent, "RestoreNull":here.parents[1],
                   "RestoreGrow":here.parent, "FramedGrowth":here, "ProbeFrame":here, "Audit":here}
        if candidate:
            modules = {"ParsedSupport":prior7, **modules}
        for mod, root in modules.items():
            shutil.copyfile(root / (mod + ".lean"), stage / (mod + ".lean"))
        if candidate:
            patch = (prior7 / "transport.patch").read_text()
            for mod in ["FiniteTyped","WireValidation"]:
                part = next(p for p in re.split(r"(?m)(?=^--- )", patch) if p.startswith(f"--- struct/{mod}.lean\n"))
                subprocess.run(["patch","--quiet","-p1"], input=part, cwd=stage, text=True,check=True)
            checked("patch","--quiet","-p0","-i",here / "7a.patch")
        for mod in modules:
            msg=checked(sdk/"lean","-DwarningAsError=true","-o",mod+".olean",mod+".lean").strip()
            if mod=="Audit":
                audit=msg
        checked(sdk/"leanchecker","FramedGrowth")
        graph,_ = runpy.run_path(str(base["selected"]/"segment-source/measure.py"))["measure"](
            sdk,stage,product,json.load(gzip.open(ledger))["modules"],["FramedGrowth","ProbeFrame"])
        own = {"RestoreNull","RestoreGrow","FramedGrowth","ProbeFrame"}
        for name,row in graph.items():
            if name in own:
                continue
            if candidate:
                key=("proof" if name in ["DecodedFrame","ParsedSupport"] else
                     "struct" if name in ["FiniteTyped","WireValidation"] else "lib") + "/" + name
                assert row == pre[key], name
            else:
                assert row == pre[name], name
        src = fixture(work)
        proof = checked(sdk/"lean","-DwarningAsError=true","--run","ProbeFrame.lean",
                        src,"$ORIGIN/providers",work).splitlines()
        costs={n:base["closure"](graph,n) for n in ["Patchelf.CLI.Flags","RestoreGrow","FramedGrowth","ProbeFrame"]}
        evidence={"product":json.load(gzip.open(ledger))["source"],"nativeLedgerSHA":digest(ledger),
                  "sdk":checked(sdk/"lean","--version").strip(),"audit":audit,"wholeProjectClosures":costs,
                  "source":digest(src),"fixtureArchive":digest(from_archive),"fixtureGenerator":digest(derive),"pageGenerator":digest(page),
                  "result":proof, "out":{name:digest(work/name) for name in ["out-false","out-true","public-false","public-true"]}}
        save=here/(variant+"-bindings.json.gz")
        result=here/(variant+"-results.json")
        if record:
            save.write_bytes(gzip.compress(json.dumps(graph,sort_keys=True).encode(),mtime=0))
            result.write_text(json.dumps(evidence,indent=2)+"\n")
        else:
            assert json.load(gzip.open(save))==graph
            assert json.loads(result.read_text())==evidence
        print(variant,costs,proof)


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--variant",choices=["599","7a"],required=True)
    for name in ["sdk","product"]:
        p.add_argument("--"+name,required=True,type=lambda x: Path(x).resolve())
    p.add_argument("--record",action="store_true")
    run(**vars(p.parse_args()))
