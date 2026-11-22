"""Check a pinned 23-module product subset, rebuild the research graph and exercise its actual readers."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import runpy
import shutil
import struct
import subprocess as sp
import tempfile

HERE = Path(__file__).resolve().parent
PRODUCT = "dc100e970cfbf7e5e2814d077e4a8b01e8166ac8"
ORDER = ("Geometry Seed SeedBytes Sim Uniform ScalarOnly License Intervals Original Shadow NoteMemoryView "
         "ReadWindow Fields HeaderProjection Fresh Alternative OnePass Resource Actual Backing Case").split()
NAMES = ["none", "moved", "pageAlias", "equalAlias", "duplicate-spelling"]
HIST = "research/production-cli-parity/"
FORCED = HIST+"interpreter-path/source-useful/native-ownership/forced-source/kernel/"
SOURCES = {n:FORCED+n+".lean" for n in ["ReadWindow","Fields","HeaderProjection"]}
SOURCES["ScalarOnly"] = HIST+"mips-runtime-debug/active-debug-add/adjacent/traversal/ScalarOnly.lean"
REFERENCE = "204648aa0e6bb19de2df672ad4d6ff1a812f367f"

def digest(b):
    return hashlib.sha256(b).hexdigest()

def git(repo, pin, path):
    return sp.check_output(["git","-C",repo,"show",pin+":"+path])

def fixtures(repo, dest):
    source = gzip.decompress((HERE.parents[2]/"61-cli-program-roles.elf.gz").read_bytes())
    script = dest/"case.sh"
    script.write_bytes(git(repo, PRODUCT, "lean/tests/cases/61-cli-program-roles.sh"))
    r = runpy.run_path(HERE.parent/"realize.py")
    elf = r["roles"](script)(source)
    row = elf.po+56*elf.which(0x6474e550)
    data = {"none": source, "moved": r["image"](source,script,"moved")[0]}
    for name,offset,align in [("pageAlias",65536,65536),("equalAlias",4096,4096)]:
        b = bytearray(source)
        if name=="equalAlias":
            b[4096:4096+1792] = source[65536:65536+1792]
            b[6317:6330] = b"\0answer\0/x\0\0\0"
        struct.pack_into("<II6Q",b,row,1,6,offset,131072,131072,1792,1792,align)
        data[name] = b
    b = bytearray(source)
    assert b[67233:67240] == b"answer\0"
    b[67233:67240] = b"/old\0\0\0"
    data["duplicate-spelling"] = b
    for n,b in data.items():
        (dest/n).write_bytes(b)

def run(repo,sdk,flat,tmp,live):
    base=json.loads(gzip.decompress((HERE.parents[3]/"main.json.gz").read_bytes()))
    original=json.loads((HERE.parent/"receipt.json").read_text())["bindings"]
    snapshots=json.loads((HERE/"lower.json").read_text())
    assert digest((sdk/"lean").read_bytes()) == base["sdk"]["lean"]
    env=dict(os.environ,LEAN_PATH=str(tmp),PATH=str(sdk)+os.pathsep+os.environ["PATH"])
    def cmd(*args):
        return sp.check_output(args,cwd=tmp,env=env,text=True)
    def deps(src):
        actual=cmd(sdk/"lean","--deps",src).splitlines()
        return sorted(str(Path(p).relative_to(tmp).with_suffix("")).replace("/",".") for p in actual
                      if Path(p).is_relative_to(tmp))
    proof={}; allrows={}
    for n,facets in snapshots.items():
        stem=n.replace(".","/")
        src=git(repo,PRODUCT,"lean/"+stem+".lean")
        row=(original if n in ["Patchelf.Elf.InitialLoadTail","Patchelf.Elf.RebackPath"] else base["modules"])[n]
        assert digest(src)==(row.get("sourceSHA") or row["facets"][".lean"])
        assert {k:v for k,v in row["facets"].items() if k!='.lean'} == {k:v for k,v in facets.items() if k!='.lean'}
        source=tmp/(stem+".lean");source.parent.mkdir(exist_ok=True,parents=True);source.write_bytes(src)
        for suff,sha in facets.items():
            if suff==".lean": continue
            inp=flat/(stem+suff)
            assert digest(inp.read_bytes())==sha,inp
            (tmp/(stem+suff)).symlink_to(inp)
        allrows[n]=dict(physical=len(src.splitlines()),direct=sorted(row["direct"]))
    for n in snapshots:
        assert allrows[n]["direct"]==deps(n.replace(".","/")+".lean"),n
    for n in ORDER:
        src=git(repo,REFERENCE,SOURCES[n]) if n in SOURCES else (HERE/(n+".lean")).read_bytes()
        (tmp/(n+".lean")).write_bytes(src)
        cmd(sdk/"lean","-DwarningAsError=true","-o",n+".olean",n+".lean")
        row=dict(physical=len(src.splitlines()),direct=deps(n+".lean"),
                 source=digest(src),olean=digest((tmp/(n+".olean")).read_bytes()))
        allrows[n]=row;proof[n]=row
    for n in ["Resource","Backing"]:
        cmd(sdk/"leanchecker",n)
    def closure(n):
        return {n}.union(*(closure(s) for s in allrows[n]["direct"]))
    def count(nodes):
        return [len(nodes),sum(allrows[n]["physical"] for n in nodes),sum(len(allrows[n]["direct"]) for n in nodes)]
    audit = ("import Resource\nimport Case\nimport Lean\nopen Lean Elab Command\nrun_elab do\n"
             "  let env ← getEnv\n  let owners := ["+",".join("`"+n for n in ORDER)+"].filterMap env.getModuleIdx?\n"
             f'  unless owners.length == {len(ORDER)} do throwError "missing owned module"\n'
             "  let mut n := 0\n  for (name,_) in env.constants.toList do\n"
             "    if (env.getModuleIdxFor? name).any owners.contains then\n"
             "      let axs ← Lean.collectAxioms name\n"
             '      unless axs.all (fun x => #[``propext,``Classical.choice,``Quot.sound].contains x) do throwError "extra axiom {name}: {axs}"\n'
             '      n := n+1\n  logInfo m!"audited {n} declarations"\n')
    (tmp/"Audit.lean").write_text(audit)
    audited=cmd(sdk/"lean","-DwarningAsError=true","Audit.lean").strip()
    fixtures(repo,tmp)
    def invoke(n,args):
        shutil.copyfile(HERE/(n+".lean"),tmp/(n+".lean"))
        return cmd(sdk/"lean","-DwarningAsError=true","--run",n+".lean",*args)
    invoke("Emit",NAMES)
    inputs={n:[digest((tmp/(n+x)).read_bytes()) for x in ["",".proposal"]] for n in NAMES}
    cases=invoke("QualifiedCase",NAMES).splitlines()
    physical=invoke("PhysicalCase",["none","moved"]).splitlines()
    processes=json.loads(cmd("python3","-IB",HERE/"processes.py",str(tmp))) if live else None
    return dict(product=PRODUCT,sdk=base["sdk"],bindings=proof,audit=audited,
                modulesLinesEdges={n:count(closure(n)) for n in ["Patchelf.Elf.RebackPath","Resource","Backing"]},
                unionWithBench=count(closure("Resource")|closure("Case")),inputsProposals=inputs,
                qualified=cases,physical=physical,processes=processes)
if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    for n in ["repo","sdk","flat"]: parser.add_argument(n,type=Path)
    parser.add_argument("--live",action="store_true")
    args=parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="reback-source-replay-") as d:
        print(json.dumps(run(args.repo.resolve(),args.sdk.resolve(),args.flat.resolve(),Path(d),args.live),indent=2))
