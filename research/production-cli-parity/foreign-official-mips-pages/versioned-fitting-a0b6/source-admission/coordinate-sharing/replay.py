"""Pass SDK_BIN, a coherent 79b85a105 LIB_PATH and the nine parent packet fixture files' directory."""
from pathlib import Path
from tempfile import TemporaryDirectory
import gzip, hashlib, json, os, struct, subprocess, sys
here = Path(__file__).resolve().parent
sdk, fixtures = Path(sys.argv[1]).resolve(), Path(sys.argv[3]).resolve()
libs = os.pathsep.join(str(Path(p).resolve()) for p in sys.argv[2].split(os.pathsep))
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
with TemporaryDirectory() as td:
    work=Path(td)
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
        def run(*args):
            return subprocess.check_output(args,cwd=stage,env=env)
        names=["SonameProjection","FittingRoles","FittingStage","FittingPublic","PublicCase"]
        for name in names:
            f=name+".lean"
            data=public[f].encode() if f in public else original(name)
            if name=="FittingStage":
                data=data.replace(b"private theorem counted",b"theorem counted")
            assert hashlib.sha256(data).hexdigest()==receipt["sources"][f]
            (stage/f).write_bytes(data)
        if mode=="candidate":
            run("patch","-p1","-i",here/"coordinate.patch")
        for mod in names:
            run("lean","-DwarningAsError=true","-o",mod+".olean",mod+".lean")
        run("leanchecker","FittingPublic")
        assert run("lean","--run","PublicCase.lean",*fs).decode().splitlines()==receipt[evidence]
        assert run("lean","--run",here/"Contrast.lean",fs[0],fs[-1]).decode().splitlines()==receipt["direct"][evidence]
        (stage/"Assoc.lean").write_bytes((here/"Assoc.lean").read_bytes())
        run("lean","-DwarningAsError=true","-o","Assoc.olean","Assoc.lean")
        run("leanchecker","Assoc")
        assert run("lean","--run",here/"AssocCase.lean").decode().strip()==receipt["association"]
