"""Compile the actual source/command proof and exercise four pinned GNU DSOs, without AOT."""
import argparse
import gzip
import hashlib
import importlib.util
import json
import os
from graphlib import TopologicalSorter
from pathlib import Path
import shutil
import struct
import subprocess as sp
import sys
from tempfile import TemporaryDirectory
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
RESEARCH = ROOT / "research"
ELF = RESEARCH / "production-cli-parity"
STORED = (RESEARCH / "denotation/page-tail/soname/mixed/ordered-cuts/declared-storage/operation-retention"
          "/typed-add/defined-pool/combined-publication/terminal-load/bootstrap/alternative-winner/fitted-bits"
          "/nix-reference/package-observer/source-schedule")
HISTORICAL = "1ec57f00c"
OLD = ["NoteMemoryView", "ProgramBacking", "AllocationBacking", "OSPathFrame", "RelocationFields", "DirectRetention", "Common"]
PROOF = ["Caller", "Index", "Selection", "OriginalCaller", "SourceCase"]
UPPER = ["AddRequest", *OLD, *PROOF]
EXTENSIONS = [".olean", ".olean.private", ".olean.server", ".ir"]
SAMPLES = ["control", "split", "path", "named-only"]
SHA = lambda data: hashlib.sha256(data).hexdigest()


def git(pin, p):
    return sp.check_output(["git", "-C", ROOT, "show", f"{pin}:{p.relative_to(ROOT)}"])


def inputs(w):
    spec = importlib.util.spec_from_file_location("fixture", ELF / "dual-path-provider/package-contract/all-runpaths/independent-readers/fixture.py")
    f = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(f)
    run = sp.run

    def add_soname(args, **kwargs):
        return run([*args, "-Wl,-soname,$ORIGIN:x"] if "client.c" in args else args, **kwargs)

    with patch.object(f.subprocess, "run", add_soname):
        f.generate(w)
    b = (w / "control").read_bytes()
    h = f.sections(b)[".dynstr"][2]
    name_pool = bytearray(b[h[4]:h[4]+h[5]])
    name_pool[name_pool.index(b"$ORIGIN\0")+1] = ord("N")
    (w / "fakepool").write_bytes(name_pool)
    sp.run(["objcopy","--rename-section",".dynstr=.rtpool","control","rename"], cwd=w,check=True)
    sp.run(["objcopy","--add-section",".dynstr=fakepool","rename","named-only"], cwd=w,check=True)
    b = bytearray((w / "named-only").read_bytes())
    sh = f.sections(b)
    struct.pack_into("<IQQ",b,sh[".dynstr"][1]+4,3,0,0)
    struct.pack_into("<I",b,sh[".dynamic"][1]+40,sh[".linked_names"][0])
    (w / "named-only").write_bytes(b)


def lower():
    sources = {n:git(HISTORICAL,STORED / "direct-retention" / (n+".lean"))
               for n in ["ProgramBacking","AllocationBacking","RelocationFields","DirectRetention"]}
    sources["NoteMemoryView"] = json.loads(gzip.decompress(git(HISTORICAL,
        STORED.parents[2] / "ordinary-source/validator-source.json.gz")))["NoteMemoryView"].encode()
    sources["OSPathFrame"] = git(HISTORICAL,ELF / "ordinary-print-rpath/joint-elected/ordered-os-payloads/evidence/slice-reuse/OSPathFrame.lean")
    first,_,_ = git(HISTORICAL,STORED / "Original.lean").partition(b"end SourceWindow\n")
    sources["Common"] = first.replace(b"import Schedule\n",b"import Patchelf.Elf.MappedPathSet\n",1)+b"end SourceWindow\n"
    return sources


def main(sdk, warm, archive, extension=None):
    normal = json.load(gzip.open(HERE.parent / "bindings.json.gz"))
    roster = normal["roster"]
    vendor = ELF / "foreign-official-mips-pages/same-spelling-mode/normal-public/vendor"
    cases = json.loads((HERE / "cases.json").read_text())
    with TemporaryDirectory(prefix="f64a-original-add-") as tmp:
        w = Path(tmp)
        lib = warm or w / "normal"
        env = dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[w,lib])),PATH=str(sdk)+":"+os.environ["PATH"])
        def cmd(*args):
            return sp.check_output(args,cwd=w,env=env,text=True)
        def compile(name):
            return cmd(sdk/"lean","-DwarningAsError=true","-o",name+".olean",name+".lean")
        for m in TopologicalSorter({m:v["direct"] for m,v in roster.items()}).static_order():
            stem = Path(m.replace(".","/"))
            row = roster[m]
            src = (git(normal["product"], ROOT / "lean" / stem.with_suffix(".lean")) if m.startswith("Patchelf.")
                   else gzip.decompress((vendor/(m+".lean.gz")).read_bytes()))
            assert SHA(src) == row["source"],m
            if not warm:
                d = lib/stem.parent
                d.mkdir(parents=True,exist_ok=True)
                (lib/stem.with_suffix(".lean")).write_bytes(src)
                sp.run([sdk/"lean","-DwarningAsError=true","-o",stem.with_suffix(".olean"),stem.with_suffix(".lean")],
                       cwd=lib,env=env,check=True,stdout=sp.DEVNULL)
            assert all(SHA((lib/stem.with_suffix(ext)).read_bytes())==v for ext,v in row["facets"].items()),m
        proof = lower() | {n:(HERE/(n+".lean")).read_bytes() for n in PROOF}
        proof["AddRequest"] = (HERE.parent/"AddRequest.lean").read_bytes()
        graph, bounds = dict(roster), {}
        for n in UPPER:
            (w/(n+".lean")).write_bytes(proof[n])
            compile(n)
            deps = cmd(sdk/"lean","--deps",n+".lean").splitlines()
            direct = sorted({str(Path(f).relative_to(t).with_suffix("")).replace("/",".")
                             for f in deps for t in (w,lib) if Path(f).is_relative_to(t)
                             and (t!=w or not Path(f).is_relative_to(lib))})
            row = dict(source=SHA(proof[n]),physical=len(proof[n].splitlines()),direct=direct,
                       facets={e:SHA((w/(n+e)).read_bytes()) for e in EXTENSIONS if (w/(n+e)).is_file()})
            bounds[n]=row
            graph[n]=row
        assert bounds["AddRequest"]["facets"][".olean"]==normal["supplemental"]["AddRequest.olean"]
        def count(*names):
            visited=set();todo=list(names)
            while todo:
                n=todo.pop()
                if n not in visited:
                    visited.add(n);todo.extend(graph[n]["direct"])
            return [len(visited),sum(graph[n]["physical"] for n in visited),sum(len(graph[n]["direct"]) for n in visited)]
        owners=",".join("`"+n for n in UPPER)
        audit = f'''import SourceCase
import Lean
open Lean Elab Command
run_elab do
  let env ← getEnv
  let owners := [{owners}].filterMap env.getModuleIdx?
  unless owners.length == {len(UPPER)} do throwError "missing module"
  let mut n := 0
  for (key,_) in env.constants.toList do
    if (env.getModuleIdxFor? key).any owners.contains then
      let aks ← Lean.collectAxioms key
      unless aks.all (fun a => #[``propext,``Classical.choice,``Quot.sound].contains a) do
        throwError "axioms {{key}} = {{aks}}"
      n := n+1
  logInfo m!"audited {{n}} declarations"
'''
        (w/"Audit.lean").write_text(audit)
        audited=cmd(sdk/"lean","-DwarningAsError=true","Audit.lean").strip()
        cmd(sdk/"leanchecker",*UPPER)
        inputs(w)
        assert {n:SHA((w/n).read_bytes()) for n in SAMPLES}==cases["source"]
        trace=cmd(sdk/"lean","-DwarningAsError=true","--run","SourceCase.lean",*SAMPLES).splitlines()
        assert trace==cases["trace"]
        assert {n:SHA((w/(n+".public")).read_bytes()) for n in SAMPLES}==cases["public"]
        receipt=dict(sdk=SHA((sdk/"lean").read_bytes()),product=normal["product"],lower=HISTORICAL,
                     upper=bounds,counts={r:count("Patchelf.Main",r) for r in ["Patchelf.Main","AddRequest","OriginalCaller","SourceCase"]},
                     axioms=audited,callerOleanBytes=(w/"Caller.olean").stat().st_size)
        if archive:
            archive.write_text(json.dumps(receipt,indent=2)+"\n")
        elif (HERE/"bindings.json").exists():
            assert receipt==json.loads((HERE/"bindings.json").read_text())
        print(json.dumps({k:v for k,v in receipt.items() if k!="upper"},indent=2))
        if extension:
            extension(w, lib, env, receipt)


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("sdk_bin",type=Path)
    parser.add_argument("--warm",type=Path,help="authenticated flat 146-module f64a donor")
    parser.add_argument("--record",type=Path,help="optional new receipt location")
    a=parser.parse_args()
    main(a.sdk_bin.resolve(),a.warm and a.warm.resolve(),a.record)
