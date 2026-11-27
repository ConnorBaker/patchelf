"""Build the ordinary SET experiment from a specified source revision in an isolated directory."""
import argparse
import hashlib
import io
import json
from pathlib import Path
import re
import subprocess
import tarfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
RESEARCH = HERE.relative_to(ROOT)
FITTING = Path("research/compact-editor/bounded-spelling-roots")
STABLE = Path("research/denotation/tests")
BATTERIES = "4af7237d146261353907b06a01b6f3fc06cfa067"
OLD_CALL = "(ElfTheory.Addition.setPath? · path req.forcePath)"
NEW_CALL = "(IndependentSet.set? · path req.forcePath req.setPath.isSome)"


def run(*args, cwd=None):
    subprocess.run(args, cwd=cwd, check=True)


def git(repo, *args):
    return subprocess.check_output(["git", *args], cwd=repo)


def archive(repo, revision, dest, *paths):
    dest.mkdir(exist_ok=True, parents=True)
    with tarfile.open(fileobj=io.BytesIO(git(repo,"archive",revision,*paths))) as source:
        source.extractall(dest, filter="data")


def digest(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()


def build(work, revision, entries=("IndependentSet","IndependentPathSuccess")):
    revision = git(ROOT,"rev-parse",revision+"^{commit}").decode().strip()
    archive(ROOT, revision, work,"editor","theory")
    archive(ROOT/"editor/proofs/.lake/packages/batteries",BATTERIES,work/"batteries")
    theory = work/"theory"
    sources = {}
    inventory = set(git(ROOT,"ls-tree","-r","--name-only",revision,"--",RESEARCH,FITTING,STABLE).decode().splitlines())

    def copy(name):
        if name in sources:
            return
        for base in (RESEARCH,FITTING,STABLE):
            path = str(base/(name+".lean"))
            if path in inventory:
                body = git(ROOT,"show",revision+":"+path)
                sources[name] = path
                (theory/(name+".lean")).write_bytes(body)
                for imported in re.findall(rb"^import ([\w.]+)",body,re.M):
                    copy(imported.decode())
                return

    for entry in entries:
        copy(entry)
        if entry not in sources:
            raise ValueError(f"{revision} has no {entry}")
    config = theory/"lakefile.toml"
    roots = json.dumps(sorted(sources))
    with config.open("a") as lake:
        lake.write('\n[[require]]\nname = "batteries"\npath = "../batteries"\n')
        lake.write('\n[[lean_lib]]\nname = "Experiment"\nroots = '+roots+'\n')
    cmd = theory/"ReplacementCmd.lean"
    if "IndependentSet" in entries:
        text = cmd.read_text()
        assert text.count(OLD_CALL) == 1
        cmd.write_text("import IndependentSet\n"+text.replace(OLD_CALL,NEW_CALL))
    run("lake","update",cwd=theory)
    if "IndependentSet" in entries:
        run("lake","build","patchelf-theory","+IndependentPathSuccess",cwd=theory)
    else:
        run("lake","build",*["+"+name+":o.export" for name in entries],cwd=theory)
        return
    exe = theory/".lake/build/bin/patchelf-theory"
    base = set(json.loads((theory/".lake/build/ir/ReplacementCmd.setup.json").read_text())["importArts"])
    evidence = set(json.loads((theory/".lake/build/ir/IndependentPathSuccess.setup.json").read_text())["importArts"])
    runpaths = {cmd,work/"editor/Editor/output.cpp"}
    for mod in base:
        name = Path(*mod.split(".")).with_suffix(".lean")
        for directory in (theory,work/"editor"):
            if (directory/name).is_file():
                runpaths.add(directory/name)
                break
    maintained = set((theory/"ElfTheory").rglob("*.lean")) | {theory/"ElfTheory.lean"}
    for mod in evidence | {"IndependentPathSuccess"}:
        if mod in sources:
            maintained.add(theory/(mod+".lean"))
        else:
            name = Path(*mod.split(".")).with_suffix(".lean")
            for directory in (theory,work/"editor"):
                if (directory/name).is_file():
                    maintained.add(directory/name)
                    break
    def tally(paths):
        data = [path.read_bytes() for path in paths]
        return dict(files=len(paths), lines=sum(len(b.splitlines()) for b in data), bytes=sum(map(len,data)))
    def origin(path):
        if path.parent == theory and path.stem in sources:
            return sources[path.stem]
        return str(path.relative_to(work))
    hashes = {origin(p):digest(p) for p in sorted(runpaths | maintained)}
    receipt = dict(source=revision,batteries=BATTERIES,argv_sha256=digest(cmd),native_sha256=digest(exe),
                   native_bytes=exe.stat().st_size,command=tally(runpaths),with_proofs=tally(runpaths | maintained),
                   command_sources=sorted(map(origin,runpaths)),
                   additional_maintained_sources=sorted(map(origin,maintained-runpaths)),
                   source_sha256=hashes,additional_packages=sorted(n for n in base | evidence if n.startswith("Batteries.")))
    (work/"argv-build.json").write_text(json.dumps(receipt,indent=2)+"\n")
    print(json.dumps(receipt,indent=2))


if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("revision")
    parser.add_argument("workspace",type=Path,help="isolated scratch tree for build products")
    args=parser.parse_args()
    build(args.workspace.resolve(),args.revision)
