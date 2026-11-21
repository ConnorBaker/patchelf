"""Rebind the selected emitter/proofs on the recorded 678 prefix and run the two original input controls."""
import argparse, gzip, hashlib, json, os, subprocess, sys, tempfile
from pathlib import Path

packet = Path(__file__).resolve().parent
repo = next(d for d in packet.parents if (d / ".git").exists())
parser = argparse.ArgumentParser()
parser.add_argument("--sdk", type=Path, required=True)
parser.add_argument("--base", type=Path, required=True, help="compiler prefix containing the recorded original 53 project modules")
parser.add_argument("--reelection", action="store_true", help="also recheck original header fields, linked and direct mapped reader conclusions")
parser.add_argument("--observers", action="store_true", help="also recheck post-repair and original provider relocation observations")
parser.add_argument("--source-layout", action="store_true", help="also recheck eligibility of the actual MIPS pool placement and four literal outputs")
parser.add_argument("--public-growth", action="store_true", help="also prove the two prior choices decline from original resources")
parser.add_argument("--finished-allocation", action="store_true", help="prove the finishing checks from source field rights and run counted operands")
parser.add_argument("--public-realization", action="store_true", help="derive the complete checked forced MIPS setter from the original source")
parser.add_argument("--mapped-counted", action="store_true", help="include actual per-page counted PHT path observations in the public realization replay")
parser.add_argument("--rel-demand", action="store_true", help="verify the two provider files with main REL symbol demands")
parser.add_argument("--joined-meaning", action="store_true", help="join REL admission, carried source proofs and the writer-independent ELF contract")
args = parser.parse_args()
args.rel_demand |= args.joined_meaning
args.public_realization |= args.mapped_counted or args.rel_demand
if args.public_realization:
    args.finished_allocation = True
if args.finished_allocation:
    args.source_layout = args.observers = True
if args.public_growth:
    args.source_layout = True
if args.observers:
    args.reelection = True
sdk, base = args.sdk.resolve() / "bin", args.base.resolve()
pins = json.loads((packet / "bindings.json").read_text())
result = json.loads((packet / "results.json").read_text())
sha = lambda f: hashlib.sha256(f.read_bytes()).hexdigest()

def blob(rev, path):
    return subprocess.check_output(["git", "-C", repo, "show", f"{rev}:{path}"])

with tempfile.TemporaryDirectory(prefix="mips-field-image-") as tmp:
    d = Path(tmp)
    src = d / "lean"
    lib = d / "lib"
    lib.mkdir()
    env = dict(os.environ, PATH=str(sdk) + ":" + os.environ["PATH"],
               LEAN_PATH=os.pathsep.join(map(str, [lib, base, d])))
    def run(*cmd, **kwargs):
        return subprocess.run(cmd, cwd=d, env=env, check=True, **kwargs)
    for mod, rec in pins.items():
        if not mod.startswith("Patchelf."):
            continue
        rel = Path(*mod.split("."))
        f = src / rel.with_suffix(".lean")
        f.parent.mkdir(parents=True, exist_ok=True)
        f.write_bytes(blob(result["source"], "lean/" + str(rel.with_suffix(".lean"))))
        assert sha(base / rel.with_suffix(".olean")) == rec["baseArtifact"], mod
        for ext in [".olean", ".olean.private", ".olean.server", ".ir"]:
            original, facade = base / rel.with_suffix(ext), lib / rel.with_suffix(ext)
            if original.is_file():
                facade.parent.mkdir(parents=True, exist_ok=True)
                facade.symlink_to(original)
    run("git", "apply", packet / "allocator.patch")
    changed = {"Patchelf.Elf.ClassPlacement", "Patchelf.Elf.ClassPathSlot"}
    done = set()
    def compile_prod(mod):
        if mod in done:
            return
        rec = pins[mod]
        for dep in rec["imports"]:
            compile_prod(dep)
        rel = Path(*mod.split("."))
        source = src / rel.with_suffix(".lean")
        assert sha(source) == rec["source"], mod
        dirty = mod in changed or any(k in changed for k in rec["imports"])
        if dirty:
            changed.add(mod)
            out = lib / rel.with_suffix(".olean")
            out.parent.mkdir(parents=True, exist_ok=True)
            for ext in [".olean", ".olean.private", ".olean.server", ".ir"]:
                (lib / rel.with_suffix(ext)).unlink(missing_ok=True)
            run(sdk / "lean", "-DwarningAsError=true", "--root", "lean", "-o", out, source)
            assert sha(out) == rec["artifact"], mod
        done.add(mod)
    compile_prod("Patchelf.Elf.ClassPathSlot")
    run(sys.executable, packet / "reuse.py")
    leaves = ["Prior", "ImageLaw", "SourceRefs", "Reached", "Scrub", "Caller"]
    for mod in [*leaves, "Check", "Ablate", "Route", "Prepared"]:
        f = d / (mod + ".lean")
        if mod != "Prior":
            f.write_bytes(((packet.parent if mod == "Scrub" else packet) / f.name).read_bytes())
        assert sha(f) == pins[mod]["source"], mod
        if mod in leaves:
            run(sdk / "lean", "-DwarningAsError=true", "-o", mod + ".olean", f.name)
            assert sha(d / (mod + ".olean")) == pins[mod]["artifact"], mod
            run(sdk / "leanchecker", mod)
    if args.reelection:
        extra_dir = packet / "reelection"
        columns = json.loads((extra_dir / "bindings.json").read_text())
        claims = json.loads((extra_dir / "results.json").read_text())
        completed = set()
        def leaf(name):
            if name not in columns or name in completed:
                return
            for dep in columns[name]["imports"]:
                leaf(dep)
            f = d / (name + ".lean")
            f.write_bytes((extra_dir / f.name).read_bytes())
            assert sha(f) == columns[name]["source"]
            if columns[name]["artifact"]:
                run(sdk / "lean", "-DwarningAsError=true", "-o", name + ".olean", f.name)
                assert sha(d / (name + ".olean")) == columns[name]["artifact"], name
                run(sdk / "leanchecker", name)
            completed.add(name)
        for name in ("Review", "Control"):
            leaf(name)
    occupied = gzip.decompress(blob("73ea49ca", "research/production-cli-parity/mips-runtime-debug/selected-name-rights/fixtures/occupied-needed.elf.gz"))
    assert occupied[2008] == 1
    for name, rec in result["sources"].items():
        f, out = d / (name + ".elf"), d / (name + ".out")
        f.write_bytes(occupied[:2008] + bytes([int(name == "occupied")]) + occupied[2009:])
        assert sha(f) == rec["elf"]["sha256"]
        for mod, claim in [("Check", "sourceWitness"), ("Route", "originalRoute"), ("Prepared", "sharedImage"), ("Ablate", "assignmentAblations")]:
            extra = [str(out)] if mod == "Prepared" else []
            lines = run(sdk / "lean", "-DwarningAsError=true", "--run", mod + ".lean", f, *extra, capture_output=True, text=True).stdout.splitlines()
            assert lines == rec[claim], (mod, name, lines)
        if args.reelection:
            readings = run(sdk / "lean", "-DwarningAsError=true", "--run", "Review.lean", f, capture_output=True, text=True)
            assert readings.stdout.splitlines() == claims["cases"][name]
            if name == "occupied":
                control = run(sdk / "lean", "-DwarningAsError=true", "--run", "Control.lean", f, capture_output=True, text=True)
                assert control.stdout.splitlines() == claims["withdrawals"]
        assert sha(out) == rec["shared"]["sha256"]
    if args.source_layout:
        run(sys.executable, packet / "source-layout" / "rebind.py")
    if args.public_growth:
        run(sys.executable, packet / "public-growth" / "rebind.py", "--base", base, "free.elf", "occupied.elf")
    if args.observers:
        run(sys.executable, packet / "observers" / "rebind.py")
    if args.finished_allocation:
        run(sys.executable, packet / "finished-allocation" / "rebind.py")
    if args.public_realization:
        run(sys.executable, packet / "public-realization" / "replay.py", "--sdk", sdk.parent, "--prepared", d, "--base", base,
            *(["--mapped"] if args.mapped_counted else []), *(["--rel-demand"] if args.rel_demand else []),
            *(["--joined-meaning"] if args.joined_meaning else []))
print("Replayed 2 source witnesses, 2 public files and 45 single-assignment withdrawals")
