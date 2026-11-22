"""Rebuild the claimed ordinary GNU and Nix ADD graph and replay both source domains."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import gzip
import hashlib
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess as sp
import sys
import tempfile

here = Path(__file__).resolve().parent
dispatch = here.parents[2]
sys.path.insert(0, str(dispatch))
sys.dont_write_bytecode = True
import prefix

product_ref = "2038804beea91f6c1f9e1d9e646a4bfb59250396"
graph = json.loads(gzip.decompress((here / "bindings.json.gz").read_bytes()))["graph"]
sha = prefix.sha


def sources(target):
    recovered = prefix.recover(prefix.ROOT, prefix.HIST, target, prefix.GRAPH)
    def recover(n):
        if n.startswith(("Cli.", "Patchelf.")) or (target / (n+".lean")).exists():
            return
        row = prefix.GRAPH[n]
        f = target / (n+".lean")
        data = sp.run(["git", "-C", prefix.ROOT, "cat-file", "blob", row["blob"]], capture_output=True).stdout
        if sha(data) != row["src"]:
            alt = recovered / f.name
            data = (alt if alt.is_file() else prefix.HIST / f.name).read_bytes()
        assert sha(data) == row["src"], n
        f.write_bytes(data)
        for dep in row["imports"]:
            recover(dep)
    recover("PrefixPublication")
    for patch in [dispatch/"prefix.patch", dispatch/"priority/file.patch", here/"offer.patch"]:
        sp.run(["patch", "-s", "-p1", "-i", patch], cwd=target, check=True)
    runpy.run_path(str(here/"retained-objects/materialize.py"))["materialize"](target)
    for f in here.glob("*.lean"):
        shutil.copyfile(f, target/f.name)


def git(path):
    return sp.check_output(["git", "-C", prefix.ROOT, "show", f"{product_ref}:{path}"])


def replay(sdk, donor, stage):
    work = stage/"proof"
    work.mkdir()
    (stage/"version").write_bytes(git("version"))
    sources(work)
    product = set(n for n in graph if n.startswith(("Cli.", "Patchelf.")))
    def module(n):
        return Path(*n.split("."))
    for n in product:
        file = module(n).with_suffix(".lean")
        dest = work/file
        dest.parent.mkdir(parents=True, exist_ok=True)
        if donor:
            shutil.copyfile(donor/file, dest)
            for ext,h in graph[n]["facets"].items():
                f = dest.with_suffix(ext)
                shutil.copyfile((donor/file).with_suffix(ext), f)
                assert sha(f.read_bytes())==h,(n,ext)
        elif n.startswith("Cli."):
            shutil.copyfile(prefix.ROOT/"lean/.lake/packages/Cli"/file, dest)
        else:
            dest.write_bytes(git("lean/"+str(file)))
    flags = (work/"Patchelf/CLI/Flags.lean").read_text()
    fragment = flags[flags.index("        let goal :=",flags.index("      let placement (keep")):]
    fragment = fragment[:fragment.index("        return ready")+len("        return ready")]
    expected = "\n".join(line[6:] for line in fragment.splitlines())
    assert (work/"ActualStage.lean").read_text().split(" := do\n",1)[1].split("\nend CoupledAdd")[0] == expected

    env = dict(os.environ, PATH=f"{sdk}:{os.environ['PATH']}", LEAN_PATH=str(work))
    for n,row in graph.items():
        assert sha((work/module(n).with_suffix(".lean")).read_bytes()) == row["sha256"], n
    def build(n):
        f = module(n)
        flags = ["-DElab.async=false"] if n == "Joined" else ["-j1"]
        sp.run([sdk/"lean","-DwarningAsError=true",*flags,"-o",f.with_suffix(".olean"),f.with_suffix(".lean")],
               cwd=work,env=env,check=True)
        for ext,h in graph[n]["facets"].items():
            assert sha((work/f.with_suffix(ext)).read_bytes())==h,(n,ext)
    def imports(n):
        out = sp.check_output([sdk/"lean","--deps",module(n).with_suffix(".lean")],cwd=work,env=env,text=True)
        deps = {".".join(p.relative_to(work).with_suffix("").parts)
                for line in out.splitlines() if (p:=Path(line)).is_relative_to(work)}
        assert deps == set(graph[n]["imports"]),n
    with ThreadPoolExecutor(6) as pool:
        todo = set(graph) - (product if donor else set())
        while todo:
            batch = sorted(n for n in todo if not todo.intersection(graph[n]["imports"]))
            assert batch
            list(pool.map(build,batch))
            todo.difference_update(batch)
        list(pool.map(imports,graph))
    sp.run([sdk/"leanchecker","--fresh","Joined"],cwd=work,env=env,check=True)
    sp.run([sdk/"lean","-DwarningAsError=true","Audit.lean"],cwd=work,env=env,check=True)
    return work,env


def exercise(sdk,work,env,stage):
    gen = runpy.run_path(str(dispatch/"replay.py"))["PRIOR"]
    generated = {f"{key}-{bool(entry)}-{hide}":f for key,entry,hide,f in gen["sources"](stage)}
    src,_ = prefix.shadow(generated["client.so-True-False"].read_bytes(), gen["FIX"]["sections"], "nobits", header="file")
    mover = runpy.run_path(str(here.parents[1]/"address-observer.py"))["move_observer"]
    main = stage/"Run.lean"
    main.write_text("import Patchelf.Main\n")
    rows = {}
    def ordinary(path,arg,dest):
        return sp.run([sdk/"lean","--run",main,"--add-rpath",arg,"--output",dest,path],
                      cwd=stage,env=env,capture_output=True,text=True)
    for addr,width in [(128,1),(135,2),(135,3),(136,1),(144,1),(135,1)]:
        key = f"{addr}-{width}"
        path,dest,cert = (stage/(key+x) for x in (".src",".out",".cert"))
        image = mover(src,addr,width)
        path.write_bytes(image)
        status = sp.check_output([sdk/"lean","--run",work/"JoinedCase.lean",path,cert],cwd=work,env=env,text=True).strip()
        dest.write_bytes(b"held")
        old = dest.stat()
        proc = ordinary(path,"x",dest)
        got = dest.read_bytes()
        row = dict(source=sha(image), qualifier=status, exit=proc.returncode, output=sha(got), diagnostic=proc.stderr.strip())
        assert not proc.stdout
        if status.startswith("published"):
            assert not proc.returncode and cert.read_bytes()==got
        elif proc.returncode:
            assert got==b"held" and (old.st_mode,old.st_mtime_ns)==(dest.stat().st_mode,dest.stat().st_mtime_ns)
        rows[key] = row
    original = Path("/nix/store/nhphqkv18x8fpf3flz0bsm1h554pawn7-glibc-2.44-57/lib/ld-linux-aarch64.so.1")
    for key,arg in [("first","$ORIGIN/../lib"),("repeat","$ORIGIN/plugins")]:
        out = stage/key
        proc = ordinary(original,arg,out)
        assert proc.returncode==0 and not proc.stdout and not proc.stderr
        label = sp.check_output([sdk/"lean","--run",prefix.HIST/"PublicationCase.lean",original,arg,key,out],cwd=stage,env=env,text=True).strip()
        rows[key] = dict(source=sha(original.read_bytes()),output=sha(out.read_bytes()),qualifier=label)
        original = out
    return rows


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("sdk",type=Path)
    parser.add_argument("--product",type=Path,help="optional verified flat 2038804be product")
    args = parser.parse_args()
    sdk = args.sdk.resolve()
    with tempfile.TemporaryDirectory(prefix="elf-gnu-original-") as tmp:
        stage = Path(tmp)
        work,env = replay(sdk,args.product.resolve() if args.product else None,stage)
        rows = exercise(sdk,work,env,stage)
        assert rows == json.loads((here/"results.json").read_bytes())
        print("Ordinary product, two file contracts, and eight command/source comparisons reproduced.")
