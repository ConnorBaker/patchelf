"""Rebuild the reader/election proof over the ordinary-source product prefix (Lean 4.29.1)."""
from pathlib import Path
import argparse, gzip, hashlib, json, os, runpy, struct, subprocess, tempfile

HERE = Path(__file__).resolve().parent
PARENT = HERE.parent.parent / "ordinary-source"
BASE = "15113183d0e1407909d782276815249138fb1c73"
SYMBOLS = "6b72ff131c5eb30d41467fc4dd14aa7f77708664"
LEAVES = "NoteMemoryView MipsPrelude StringReads PlanRefs All Windows Names Tables Election FitNames".split()


def sha(data):
    return hashlib.sha256(data).hexdigest()


def load(path):
    return json.loads(gzip.decompress(path.read_bytes()))


def blob(repo, key):
    return subprocess.check_output(["git", "-C", repo, "cat-file", "blob", key])


def traversal(repo,n):
    if n == "PlanRefs":
        old = blob(repo, "12ea7b24b0b1cdeb5e9a89d4074ed27238862797")
        return old[:old.index(b"theorem chosen")] + b"end VersionSupport.PlanName\n"
    old = blob(repo, "65f2795f4cb9fb948bf14050e03779abc0ae1ba6")
    return (b"import Patchelf.Elf.StoredNeeded\nnamespace VersionSupport\n" +
        old[old.index(b"def allFacts"):old.index(b"def wordResource")] + b"\nend VersionSupport\n")


def fixtures(repo, w):
    runpy.run_path(str(PARENT / "replay.py"))["fixtures"](w)
    b = gzip.decompress(blob(repo, "92e78b853a6297fe44e37d739771edf4a8f6e7ee"))
    (w / "ver").write_bytes(b)
    for move in [True, False]:
        for referenced in [False, True]:
            x = bytearray(b)
            if move:
                for pos in [0x20000, 0x30000]:
                    struct.pack_into("<Q", x, pos + 24, 70)
            else:
                x[0xa00 + 68] = 33
            if referenced:
                struct.pack_into("<I", x, 0x240 + 4*24, 69 if move else 68)
            name = ("inner" if move else "nested") + ("-symbol" if referenced else "-clear")
            (w / name).write_bytes(x)
    x = bytearray(b)
    struct.pack_into("<I", x, 0x10418 + 13*64 + 40, 20)
    x[0x249f0+31:0x249f0+42] = b"libthere.so"
    (w / "split").write_bytes(x)


def replay(repo, sdk, lib, w):
    parent = load(PARENT / "bindings.json.gz")
    env = os.environ | {"PATH":str(sdk)+os.pathsep+os.environ["PATH"], "LEAN_PATH":str(w)+os.pathsep+str(lib)}
    def run(args, expected=True):
        p = subprocess.run(args, cwd=w, env=env, capture_output=True, text=True)
        if expected and p.returncode:
            raise RuntimeError(p.stdout + p.stderr)
        return p
    def recovered(n):
        if n in ["PlanRefs","All"]:
            return traversal(repo,n)
        if n == "NoteMemoryView":
            return load(PARENT / "validator-source.json.gz")[n].encode()
        if n in ["MipsPrelude", "StringReads"]:
            return blob(repo, {"MipsPrelude":"17d412d42d12a30e0dc59aca8506b29b08a7f64e",
                "StringReads":"ee128f61e9be9f0162414416c564abe2b70d9d07"}[n])
        return (HERE / (n+".lean")).read_bytes()
    records = {}
    for n in LEAVES:
        file = w/(n+".lean")
        file.write_bytes(recovered(n))
        run([sdk/"lean","-DwarningAsError=true","-DmaxHeartbeats=200000","-o",n+".olean",file.name])
        deps = []
        for ln in run([sdk/"lean","--deps",file.name]).stdout.splitlines():
            path = Path(ln)
            for root in [w,lib]:
                if path.is_relative_to(root):
                    deps.append(".".join(path.relative_to(root).with_suffix("").parts))
        records[n] = {"source":sha(file.read_bytes()),"physical":len(file.read_bytes().splitlines()),
            "facets":{".olean":sha((w/(n+".olean")).read_bytes())},"direct":sorted(set(deps))}
    assert records["NoteMemoryView"] == parent["NoteMemoryView"], "mixed parent research module"
    def cone(*names):
        todo = list(names)
        seen = set()
        while todo:
            n = todo.pop()
            if n not in seen:
                seen.add(n)
                row = records.get(n) or parent[n]
                todo.extend(row["direct"])
                if n not in records:
                    for ext,h in row["facets"].items():
                        f = lib/Path(*n.split(".")).with_suffix(ext)
                        assert sha(f.read_bytes()) == h, (n,ext)
        return seen
    groups = {k:cone(*v) for k,v in {"Flags":["Patchelf.CLI.Flags"],"elected":["Election"],
        "fit":["FitNames"],"all":["FitNames","Windows"]}.items()}
    # The optional AtCommand upper is pinned in the parent ledger. It is counted by source here only.
    def parent_only(n):
        todo, seen = [n],set()
        while todo:
            k=todo.pop()
            if k not in seen:
                seen.add(k)
                todo.extend(parent[k]["direct"])
        return seen
    groups["AtCommand"] = parent_only("AtCommand")
    groups["unionWithAtCommand"] = groups["AtCommand"] | groups["all"]
    counts = {k:[len(s),sum((records.get(n) or parent[n])["physical"] for n in s),
        sum(len((records.get(n) or parent[n])["direct"]) for n in s)] for k,s in groups.items()}
    run([sdk/"leanchecker","FitNames"])
    run([sdk/"leanchecker","Windows"])
    audit = run([sdk/"lean","-DwarningAsError=true","-DmaxHeartbeats=200000",HERE/"Audit.lean"]).stdout.strip()
    fixtures(repo,w)
    trials = []
    def case(file, driver, options):
        p = run([sdk/"lean","--run",HERE/driver,file,*options],False)
        trials.append([file,sha((w/file).read_bytes()),options,p.returncode,p.stdout.strip(),p.stderr.strip()])
    for inp in ["watched","ver","separate","shared","inner-clear","inner-symbol","split"]:
        for mode in ["15","29"]:
            case(inp,"FitCases.lean",["x", mode])
    case("ver","FitCases.lean",["counted","29"])
    for test in ["ok","one-tag","one-pool","other-index","other-name","stop"]:
        case("split","SplitCases.lean",[test])
    return {"parent":BASE,"leaves":records,"counts":counts,"audit":audit,"cases":trials}


if __name__ == "__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    for name in ["repo","sdk","lib"]:
        ap.add_argument(name,type=Path)
    a=ap.parse_args()
    with tempfile.TemporaryDirectory(prefix="patchelf-elected-strings-") as t:
        r=replay(a.repo.resolve(),a.sdk.resolve(),a.lib.resolve(),Path(t))
    print(json.dumps(r,sort_keys=True,indent=2))
