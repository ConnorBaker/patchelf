"""Rebuild both product/proof graphs and exercise the actual file-producing public certifier."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile
import tempfile

HERE = Path(__file__).resolve().parent
REPO = next(p for p in HERE.parents if (p / ".git").exists())
PUBLIC = next(p for p in HERE.parents if p.name == "public-realization")
PARENT = PUBLIC / "selected-meaning/both-modes"
OCCUPIED = "research/production-cli-parity/mips-runtime-debug/selected-name-rights/fixtures/occupied-needed.elf.gz"
LIBFOO = "research/production-cli-parity/foreign-official-mips-pages/version-filename-origin/libfoo.gz"
def read(path):
    return json.loads(gzip.decompress(path.read_bytes()))
def git(rev, path):
    return subprocess.check_output(["git", "-C", REPO, "show", f"{rev}:{path}"])
def digest(data):
    return hashlib.sha256(data).hexdigest()
def require(condition, label):
    if not condition:
        raise RuntimeError(str(label))
def main():
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("--sdk", type=Path, required=True, help="pinned Lean 4.29.1 root")
    args.add_argument("--editor", type=Path, help="also compare the ordinary aecca572 executable")
    args.add_argument("--receipt", type=Path, help="write results outside the temporary directory")
    flags = args.parse_args()
    require(__debug__, "IR validation requires Python without -O")
    sdk = flags.sdk.resolve()
    if flags.editor:
        require(digest(flags.editor.resolve().read_bytes())=="53cc043e0cd17e483673d38db11b3cddc9057d009763ad4735039e22f8ba89c3","aecca572 ordinary executable SHA256")
    old = read(PARENT / "bindings.json.gz")
    new = read(HERE / "bindings.json.gz")
    route = read(HERE / "routes.json.gz")
    fixtures = json.loads((HERE / "outputs.json").read_text())
    build_count = {}
    with tempfile.TemporaryDirectory(prefix="mips-nine-public-") as tmp, tarfile.open(HERE / "generated-sources.tar.gz") as generated:
        work = Path(tmp)
        def source(n, h):
            entry = route[h]
            if isinstance(entry, list) and entry[0].startswith("aecca572"):
                rel = Path(entry[1])
                product = work/"product-source"
                (product/rel).parent.mkdir(parents=True,exist_ok=True)
                (product/rel).write_bytes(git("f400bea0a4eff246562695bfc26b4ea419da0b17",rel))
                subprocess.run(["git","apply",HERE.parent/"f400.patch"],cwd=product,check=True)
                data = (product/rel).read_bytes()
            elif isinstance(entry, list):
                data = git(*entry)
            else:
                require(entry == n, n)
                data = generated.extractfile(f"{n}-{h[:9]}.lean").read()
            require(digest(data) == h, (n, h))
            return data
        def command(folder, *argv, capture=False):
            return subprocess.run(argv, cwd=folder, env=dict(os.environ, PATH=str(sdk / "bin")+":"+os.environ["PATH"],
                LEAN_PATH=str(folder)), check=True, stdout=subprocess.PIPE if capture else None).stdout
        version = command(work,"lean","--version",capture=True).decode().strip()
        require("version 4.29.1, aarch64-unknown-linux-gnu, commit f72c35b3f637c8c6571d353742168ab66cc22c00" in version,version)
        print(version,flush=True)
        def assemble(folder, graph, base=None):
            folder.mkdir()
            done = set()
            changed = set()
            def build(n):
                if n in done:
                    return
                row = graph[n]
                for dep in row["direct"]:
                    build(dep)
                rel = Path(*n.split("."))
                src = rel.with_suffix(".lean")
                obj = rel.with_suffix(".olean")
                (folder/src).parent.mkdir(parents=True, exist_ok=True)
                (folder/src).write_bytes(source(n, row["source"]))
                found = {}
                for line in command(folder, "lean", "--deps", src, capture=True).decode().splitlines():
                    dep = Path(line)
                    if dep.is_relative_to(sdk):
                        continue
                    key = ".".join(dep.relative_to(folder).with_suffix("").parts)
                    found[key] = digest(dep.read_bytes())
                require(found == row["direct"], (n, "compiler imports", found, row["direct"]))
                if base and old.get(n, {}).get("source") == row["source"] and changed.isdisjoint(found) and found==old[n]["direct"]:
                    for ext in [".olean", ".ir", ".olean.private", ".olean.server"]:
                        f = rel.with_suffix(ext)
                        if (base/f).exists():
                            os.link(base/f, folder/f)
                else:
                    changed.add(n)
                    command(folder, "lean", "-DwarningAsError=true", "-o", obj, src, capture=True)
                require(digest((folder/obj).read_bytes()) == row["artifact"], (n, "facet SHA256"))
                done.add(n)
            for n in graph:
                build(n)
            build_count[folder.name] = [len(done),len(changed),sum(len(r["direct"]) for r in graph.values())]
            print(folder.name, build_count[folder.name], flush=True)
        base, target = work/"dc020613b", work/"aecca572"
        assemble(base, old)
        assemble(target, new, base)
        command(base, "leanchecker", "PublicFile")
        for n in ["HistoryNames", "PublicFile"]:
            command(target, "leanchecker", n)
        exp = HERE/"previous"
        subprocess.run([sys.executable, exp/"recover.py", base, base/"Previous.lean"],check=True)
        require(digest((base/"Previous.lean").read_bytes()) == "64827fb795771f0d3e586159e4a63a303196fef653cb349a297b43ed0ad07418", "historical source traversal")
        shutil.copyfile(base/"Previous.lean",target/"Previous.lean")
        shutil.copyfile(exp/"LegacyBaseline.lean",base/"HistoryNames.lean")
        shutil.copyfile(exp/"PreviousExact.lean",base/"PreviousExact.lean")
        shutil.copyfile(exp/"PreviousTransfer.lean",target/"PreviousTransfer.lean")
        supplement = json.loads((exp/"extra-bindings.json").read_text())
        for stage, roots in [(base,["HistoryNames","Previous","PreviousExact"]), (target,["Previous","PreviousTransfer"])]:
            for n in roots:
                command(stage,"lean","-DwarningAsError=true","-o",n+".olean",n+".lean")
                binding = supplement[stage.name]["leaves"][n]
                require(digest((stage/(n+".lean")).read_bytes())==binding["source"] and
                    digest((stage/(n+".olean")).read_bytes())==binding["artifact"],(stage.name,n,"supplemental binding"))
                direct = {}
                for line in command(stage,"lean","--deps",n+".lean",capture=True).decode().splitlines():
                    dep = Path(line)
                    if not dep.is_relative_to(sdk):
                        direct[".".join(dep.relative_to(stage).with_suffix("").parts)] = digest(dep.read_bytes())
                require(direct==binding["direct"],(stage.name,n,"supplemental imports"))
            command(stage,"leanchecker",roots[-1])
            probe = stage/"IRProfile.lean"
            probe.write_bytes((exp/"IRProfile.lean").read_bytes())
            subprocess.run([sdk/"bin/lean","-DwarningAsError=true","-s","131072",probe],cwd=stage,
                env=dict(os.environ,LEAN_PATH=str(stage),IR_OUTPUT=str(stage/"reachable.jsonl")),check=True)
        import runpy
        comparison = runpy.run_path(str(exp/"compare.py"))["compare"](base/"reachable.jsonl",target/"reachable.jsonl")
        require(comparison == {"functions":2286,"internalRenames":42},comparison)
        print("historical public qualification",comparison,flush=True)
        raw = gzip.decompress(git("8d7683ef2f9375d7602b9f435108fb4ffeab51ae", OCCUPIED))
        require(raw[2008] == 1, "occupied byte")
        for n,b in [("free",0),("occupied",1)]:
            (target/(n+".elf")).write_bytes(raw[:2008]+bytes([b])+raw[2009:])
        (base/"provider.elf").write_bytes(gzip.decompress(git("471decca", LIBFOO)))
        command(base, "lean", "--run", "Fixtures.lean", "provider.elf")
        for k in ["prepared","occupied"]:
            shutil.copyfile(base/("provider.elf."+k),target/("provider.elf."+k))
        import runpy
        variant = runpy.run_path(str(HERE.parents[1]/"fixtures.py"))["variants"]
        for n,tag in [("free.elf",0x6ffffefc),("provider.elf.prepared",0x7ffffffd)]:
            for k,b in variant(target/n,tag):
                (target/(n+"."+k)).write_bytes(b)
        for n,b in runpy.run_path(str(HERE.parent/"same.py"))["make"]((target/"provider.elf.prepared.shared").read_bytes()):
            (target/n).write_bytes(b)
        shutil.copyfile(base/"PublicModeCases.lean",target/"PublicModeCases.lean")
        for i,case in enumerate(fixtures):
            n = case["name"]
            raw = b"$ORIGIN/libss" if n in ["same-index","other-index","provider.elf.prepared.shared","provider.elf.prepared.separate"] else b"/nonexistent:$ORIGIN/libs"
            (target/"request").write_bytes(raw)
            require(digest((target/n).read_bytes()) == case["source"], n)
            command(target, "lean", "--run", "PublicModeCases.lean", n, "request", "cert")
            for force,h in case["results"].items():
                require(digest((target/("cert"+force)).read_bytes()) == h, (n,force))
                if flags.editor:
                    command(target, flags.editor.resolve(), *(["--force-rpath"] if force=="true" else []),
                        "--set-rpath", raw.decode("ascii"), "--output", "ordinary", n)
                    require((target/"ordinary").read_bytes()==(target/("cert"+force)).read_bytes(),(n,force,"ordinary"))
            print(i+1,n,flush=True)
        if flags.receipt:
            flags.receipt.write_text(json.dumps(dict(graphs=build_count,files=20,oldDomain=comparison,kernels=["dc020613b.PublicFile","aecca572.PublicFile","aecca572.HistoryNames","dc020613b.PreviousExact","aecca572.PreviousTransfer"]),indent=2)+"\n")
if __name__=="__main__":
    main()
