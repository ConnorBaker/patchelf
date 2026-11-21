"""Pass SDK_BIN, a coherent 79b85a105 LIB_PATH and the nine parent packet fixture files' directory."""
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse, gzip, hashlib, json, os, shlex, shutil, struct, subprocess, sys
here = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("sdk", type=Path)
parser.add_argument("libs")
parser.add_argument("fixtures", type=Path)
parser.add_argument("--recover-product", action="store_true",
                    help="recompile pinned ClassPathSlot over the verified donor dependencies")
args = parser.parse_args()
sdk, fixtures = args.sdk.resolve(), args.fixtures.resolve()
donors = [Path(p).resolve() for p in args.libs.split(os.pathsep)]
pins = json.loads((here/"prefix.json").read_text())
receipt = json.loads((here/"result.json").read_text())
def git(ref):
    return subprocess.check_output(["git","show",ref],cwd=here)
repo = Path(subprocess.check_output(["git","rev-parse","--show-toplevel"],cwd=here,text=True).strip())
routes = json.loads(gzip.decompress((here.parent/"bindings.json.gz").read_bytes()))["nodes"]
def original(name):
    route = routes[name]["route"]
    if "local" in route:
        return git("3e794d59c:"+(here.parent/route["local"]).relative_to(repo).as_posix())
    return git(route["commit"]+":"+route["path"])
def run(*args, cwd, env):
    result = subprocess.run(args, cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if result.returncode:
        print(f"{shlex.join(map(str, args))} (in {cwd})", file=sys.stderr, flush=True)
        sys.stderr.buffer.write(result.stdout)
        raise SystemExit(result.returncode)
    return result.stdout

def digest(data):
    return hashlib.sha256(data).hexdigest()

def bind(work):
    lib = work/"lib"
    slot = Path("Patchelf/Elf/ClassPathSlot")
    facets = (".olean", ".olean.private", ".olean.server", ".ir")
    names = routes.keys() - {"FittingRoles", "SonameProjection", "FittingStage"}
    hashes = {}
    def record(rel):
        for ext in facets:
            f = rel.with_suffix(ext)
            if (lib/f).exists():
                hashes[f.as_posix()] = digest((lib/f).read_bytes())
    def verify(key):
        actual = digest(json.dumps(hashes, sort_keys=True, separators=(",", ":")).encode())
        if actual != pins[key]:
            raise SystemExit(f"incompatible proof or interpreter facets ({key}): {actual}, expected {pins[key]}")
    for name in sorted(names, key=lambda n: (n == "Patchelf.Elf.ClassPathSlot", n)):
        rel = Path(*name.split("."))
        if rel == slot:
            verify("donorFacets")
            if args.recover_product:
                source = git(receipt["product"] + ":lean/" + slot.as_posix() + ".lean")
                assert digest(source) == pins["productSource"]
                src = work/"src"
                f = src/slot.with_suffix(".lean")
                f.parent.mkdir(parents=True)
                f.write_bytes(source)
                run(sdk/"lean", "-DwarningAsError=true", "-R", src, "-o", lib/slot.with_suffix(".olean"), f,
                    cwd=work, env=dict(os.environ, LEAN_PATH=str(lib)))
                record(slot)
                continue
        donor = next((d for d in donors if (d/rel.with_suffix(".olean")).is_file()), None)
        if donor is None:
            raise SystemExit(f"missing donor module {name}")
        expected = pins["productOlean"] if rel == slot else (
            pins["mappedRequirementsOlean"] if name == "Patchelf.Elf.MappedRequirements" else routes[name]["olean"])
        actual = digest((donor/rel.with_suffix(".olean")).read_bytes())
        if actual != expected:
            raise SystemExit(f"incompatible {name}: {actual}, expected {expected} for {receipt['product']}")
        (lib/rel).parent.mkdir(parents=True, exist_ok=True)
        for ext in facets:
            f = rel.with_suffix(ext)
            if (donor/f).is_file():
                shutil.copyfile(donor/f, lib/f)
        record(rel)
    verify("allFacets")
    return str(lib)

with TemporaryDirectory() as td:
    work=Path(td)
    libs = bind(work)
    original_elf=gzip.decompress(git("471decca:research/production-cli-parity/foreign-official-mips-pages/version-filename-origin/source.gz"))
    assert (fixtures/"source").read_bytes()==original_elf
    split=bytearray(original_elf)
    pos=original_elf.index(bytes(8),0x404,0x780)
    assert struct.unpack_from("<I",split,52+32*6)[0]==2
    struct.pack_into("<IIIII",split,52+32*6+4,pos,0x400000+pos,0x400000+pos,8,8)
    (work/"split").write_bytes(split)
    fs=[fixtures/name for name in ["source","source-full","inactive","inactive-full","need-inside","need-inside-full","pool-addr","sym-addr","both-link"]]+[work/"split"]
    public=json.loads(gzip.decompress((here/"early-public-inputs.json.gz").read_bytes()))
    for mode,evidence in [("baseline","before"),("candidate","after")]:
        stage=work/mode
        stage.mkdir()
        env=dict(os.environ,PATH=str(sdk)+os.pathsep+os.environ["PATH"],LEAN_PATH=str(stage)+os.pathsep+libs)
        def check(*cmd):
            return run(*cmd, cwd=stage, env=env)
        names=["SonameProjection","FittingRoles","FittingStage","FittingPublic","PublicCase"]
        for name in names:
            f=name+".lean"
            data=public[f].encode() if f in public else original(name)
            if name=="FittingStage":
                data=data.replace(b"private theorem counted",b"theorem counted")
            assert hashlib.sha256(data).hexdigest()==receipt["sources"][f]
            (stage/f).write_bytes(data)
        if mode=="candidate":
            check("patch","-p1","-i",here/"coordinate.patch")
        for mod in names:
            check("lean","-DwarningAsError=true","-o",mod+".olean",mod+".lean")
            assert digest((stage/(mod+".olean")).read_bytes()) == receipt[mode][mod], mod
        check("leanchecker","FittingPublic")
        assert check("lean","--run","PublicCase.lean",*fs).decode().splitlines()==receipt[evidence]
        assert check("lean","--run",here/"Contrast.lean",fs[0],fs[-1]).decode().splitlines()==receipt["direct"][evidence]
        (stage/"Assoc.lean").write_bytes((here/"Assoc.lean").read_bytes())
        check("lean","-DwarningAsError=true","-o","Assoc.olean","Assoc.lean")
        check("leanchecker","Assoc")
        assert check("lean","--run",here/"AssocCase.lean").decode().strip()==receipt["association"]
print(f"Verified {pins['moduleCount']} modules and {pins['facetCount']} facets. Both ten-case comparisons and kernel checks passed.")
