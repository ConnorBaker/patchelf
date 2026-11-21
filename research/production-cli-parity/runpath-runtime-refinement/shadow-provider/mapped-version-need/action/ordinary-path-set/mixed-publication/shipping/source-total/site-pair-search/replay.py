"""Rebuild the six affected project modules on a supplied 4f/Q compiled donor."""
import argparse, gzip, hashlib, json, os, pathlib, subprocess, tempfile

P = pathlib.Path
HERE = P(__file__).resolve().parent
PIN = "c642dd1cb679740035979f1334d0fe7a01e39e18"
p = argparse.ArgumentParser()
p.add_argument("repo", type=P)
p.add_argument("prefixes", help="colon-separated compiled 4f/Q roots, highest priority first")
p.add_argument("fixtures", type=P, help="both-b through hold4 and original pkg/one via --one")
p.add_argument("--one", type=P, required=True)
args = p.parse_args()
repo, fixtures, one = (v.resolve() for v in (args.repo, args.fixtures, args.one))
tiers = [P(x).resolve() for x in args.prefixes.split(os.pathsep)]
records = json.load(gzip.open(HERE/"before.json.gz"))
def pick(file):
    return next(root/file for root in tiers if (root/file).is_file())
def sha(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()
def git(file):
    return subprocess.check_output(["git","-C",repo,"show",f"{PIN}:{file}"])
for name,row in records.items():
    base = P(name.replace(".", "/"))
    for ext,h in {".lean":row["source"],".olean":row["artifact"],**row["facets"]}.items():
        assert sha(pick(base.with_suffix(ext))) == h, (name, ext)
with tempfile.TemporaryDirectory(prefix="pair-search-replay-") as tmp:
    folder = P(tmp)
    lib = folder/"product"/"lean"
    lib.mkdir(parents=True)
    (lib.parent/"version").write_bytes(git("version"))
    changed={"Patchelf.Elf.MixedPathSpelling","Patchelf.CLI.Flags","Patchelf.Main","ProjectChangedFile","Q","PairLaw"}
    for name,row in records.items():
        if name in changed: continue
        base=P(name.replace(".","/"))
        for ext in [".olean",*row["facets"]]:
            dest=lib/base.with_suffix(ext)
            dest.parent.mkdir(parents=True,exist_ok=True)
            dest.symlink_to(pick(base.with_suffix(ext)).resolve())
    env = dict(os.environ, LEAN_PATH=str(lib))
    def run(cmd, work=lib, extras=None):
        result=subprocess.run(cmd, cwd=work, env={**env,**(extras or {})},
                              stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        if result.returncode: raise RuntimeError(f"{cmd}: {result.stdout.decode()}")
        return result.stdout
    for name in ["Patchelf.Elf.MixedPathSpelling","Patchelf.CLI.Flags","Patchelf.Main",
                 "ProjectChangedFile","Q","PairLaw"]:
        source = P(name.replace(".","/")).with_suffix(".lean")
        f = lib/source
        f.parent.mkdir(parents=True,exist_ok=True)
        f.write_bytes(git("lean/"+str(source)) if name.startswith("Patchelf.") else
                      ((HERE/source) if (HERE/source).exists() else pick(source)).read_bytes())
        print(run(["lean","-DwarningAsError=true","-o",source.with_suffix(".olean"),source]).decode(),end="")
    run(["leanchecker","Patchelf.Main","Q","PairLaw"])
    cases=json.loads((HERE/"cases.json").read_text())
    for name,rec in cases.items():
        src=folder/("case-"+name)
        blob=(one if name in ["old","linux"] else fixtures/name).read_bytes()
        src.write_bytes((blob[:7]+bytes([3])+blob[8:]) if name=="linux" else blob)
        assert sha(src)==rec["source"],name
        out=src.with_suffix(".actual")
        out.write_bytes(b"sentinel")
        observed=run(["lean",HERE/"Actual.lean"],extras={"PKG":str(src)})
        assert observed.decode()==rec["normal"] and sha(out)==rec["output"],name
    selected=["case-"+n for n in list(cases)[:8]]
    assert run(["lean","--run",HERE/"Probe.lean",*selected],folder)==(HERE/"winner.cases").read_bytes()
    assert run(["lean","--run",HERE/"QCases.lean",*selected[:4],selected[7]],folder)==(HERE/"winner.Q").read_bytes()
    assert run(["lean","--run",HERE/"Priority.lean"])==(HERE/"priority.log").read_bytes()
    print("PASS six-module reverse, three kernels, ten normal cases, eight exact plans, five source qualifiers, priority and overlap controls")
