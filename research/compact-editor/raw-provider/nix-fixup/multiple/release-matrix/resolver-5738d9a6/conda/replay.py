"""Build a versioned .conda package twice at the same path and run its actual loader."""
import gzip
import hashlib
import importlib.metadata
import inspect
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

from conda_build import api
from conda_package_handling import api as archive

HERE = Path(__file__).resolve().parent
REPO = next(p for p in HERE.parents if (p / "editor/Main.lean").is_file())
BUILDER = REPO / "research/compact-editor/version-interface/conda-post/replay.py"
APP = Path("bin/condaanswer")
LIB = Path("lib/libcondaanswer.so.1")


def digest(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()


def call(cmd, **kwargs):
    return subprocess.run(cmd, capture_output=True, text=True, **kwargs)


def one(root, native, installer):
    recipe = root / "recipe-default"
    recipe.mkdir()
    (recipe / "meta.yaml").write_text("package:\n  name: reloccondaprobe\n  version: '1.0'\nbuild:\n  number: 0\n")
    shutil.copyfile(HERE / "build.sh", recipe / "build.sh")
    tools = root / "tools"
    tools.mkdir()
    # Record the actual ELF operand, its identity before/after and the exact callee.
    wrapper = tools / "patchelf"
    wrapper.write_text("#!/usr/bin/python3\n" + """
import json,os,subprocess,sys,hashlib
from pathlib import Path
p=Path(sys.argv[-1])
digest=lambda:hashlib.sha256(p.read_bytes()).hexdigest()
before=digest()
rc=subprocess.run([os.environ["BOUND_TOOL"],*sys.argv[1:]]).returncode
with open(os.environ["BOUND_LOG"],"a") as f:print(json.dumps([sys.argv[1:],before,digest(),rc]),file=f)
sys.exit(rc)
""")
    wrapper.chmod(0o755)
    env = os.environ | dict(CONDA_ROOT_PREFIX=str(root/"empty"),CONDA_ENVS_PATH=str(root/"envs"),
                            CONDA_PKGS_DIRS=str(root/"cache"), CONDA_SOLVER="classic",CONDA_OFFLINE="true",
                            HOME=str(root/"home"),PATH=str(tools)+":"+os.defpath,LC_ALL="C",
                            BOUND_TOOL=str(native), BOUND_LOG=str(root/"calls"))
    (root/"home").mkdir()
    trace=root/"exec.trace"
    b=call(["strace","-f","-qq","-s","1024","-e","execve","-o",trace,sys.executable,"-B",BUILDER,
            "--build",root,"default"],env=env)
    assert b.returncode==0,(b.stdout,b.stderr)
    rows=[json.loads(x) for x in (root/"calls").read_text().splitlines()]
    assert len(rows)==4 and all(code==0 for _,_,_,code in rows)
    assert len([s for s in trace.read_text().splitlines() if f'execve("{native}",' in s and s.endswith('= 0')])==4
    assert sorted((args[:-1],Path(args[-1]).name) for args,*_ in rows)==sorted([
        (["--print-rpath"],APP.name),(["--print-rpath"],LIB.name),
        (["--force-rpath","--set-rpath","$ORIGIN/../lib"],APP.name),
        (["--force-rpath","--set-rpath","$ORIGIN/."],LIB.name)])
    pkg,=(root/"out-default").glob("*/*.conda");dist=pkg.name
    unpack=root/"unpacked";archive.extract(str(pkg),str(unpack))
    paths=json.loads((unpack/"info/paths.json").read_text())["paths"]
    assert {r["_path"] for r in paths}=={str(APP),str(LIB)} and all(not r.get("prefix_placeholder") for r in paths)
    files={r["_path"]:digest(unpack/r["_path"]) for r in paths}
    assert all(r["sha256"]==files[r["_path"]] for r in paths)
    prefix=Path(next(args[-1] for args,*_ in rows if Path(args[-1]).name==APP.name)).parent.parent
    assert prefix.is_relative_to(root/"build-default")
    # Retire both the build tree and an independent copy of the extracted payload.
    shutil.rmtree(root/"build-default",ignore_errors=False)
    shutil.rmtree(unpack)
    assert not prefix.exists()
    public={}
    for f in (APP,LIB):
        path="$ORIGIN/../lib" if f==APP else "$ORIGIN/."
        public[str(f)]={"rpath":path}
    runs=[]
    def observe(site,failed=False):
        r=call([site/APP],cwd="/",env={"LC_ALL":"C"})
        assert r.returncode==(127 if failed else 73),(r.stdout,r.stderr)
        if failed: assert LIB.name in r.stderr and not r.stdout
        else: assert Path(r.stdout.strip())==site/LIB and not r.stderr
        runs.append({"site":site.name,"exit":r.returncode,"stdout":r.stdout,"stderr":r.stderr})
    def install(site):
        e=env|dict(MAMBA_ROOT_PREFIX=str(root/"mamba"),CONDA_PKGS_DIRS=str(root/"install-cache"))
        r=call([installer,"--no-rc","create","--offline","-y","-p",site,pkg],env=e)
        assert r.returncode==0,(r.stdout,r.stderr)
        metadata,=(site/"conda-meta").glob("reloccondaprobe-*.json")
        assert set(json.loads(metadata.read_text())["files"])=={str(APP),str(LIB)}
        for f in (APP,LIB):
            file=site/f
            assert digest(file)==files[str(f)] and os.fsencode(prefix) not in file.read_bytes()
            dyn=call(["readelf","-dW",file],check=True).stdout
            deps=call(["readelf","-VW",file],check=True).stdout
            assert "(RPATH)" in dyn and "["+public[str(f)]["rpath"]+"]" in dyn and "(RUNPATH)" not in dyn
            assert "CONDAANSWER_1" in deps
            if f==APP: assert f"File: {LIB.name}" in deps and f"[{LIB.name}]" in dyn
            public[str(f)]["version_evidence"]=[line.strip() for line in deps.splitlines() if "CONDAANSWER_1" in line or f"File: {LIB.name}" in line]
    a,moved,second=(root/x for x in ("install","moved","second"))
    install(a);observe(a);a.rename(moved);assert not a.exists();observe(moved)
    parked=root/"withdrawn";(moved/LIB).rename(parked);observe(moved,True)
    parked.rename(moved/LIB);observe(moved)
    shutil.rmtree(moved);install(second);observe(second)
    return dict(native_sha256=digest(native),build_prefix=str(prefix),build_prefix_removed=True,
                package=dist,package_sha256=digest(pkg),file_sha256=files,calls=rows,paths=paths,
                public=public,processes=runs)


if __name__=="__main__":
    candidate,reference,destination=map(lambda x:Path(x).resolve(),sys.argv[1:])
    versions={n:importlib.metadata.version(n) for n in ("conda","conda-build","conda-index","conda-package-handling","lief")}
    installer=Path(shutil.which("micromamba")).resolve()
    result={"source_commit":"5738d9a6cb3bf873fc59cf5767314215174d5d77",
            "upstream_cpp_and_tests":"2b4b49d36b62690860414dd127f567be4f1f3208",
            "versions":versions,"micromamba":{"version":call([installer,"--version"],check=True).stdout.strip(),"sha256":digest(installer)},
            "builder_sha256":digest(BUILDER),"recipe_sha256":digest(HERE/"build.sh"),"runner_sha256":digest(Path(__file__)),
            "python":sys.version,"profiles":{}}
    croot=Path(inspect.getfile(api)).parent.parent
    result["conda_build_source"]={p:digest(croot/p) for p in ("conda_build/api.py","conda_build/post.py","conda_build/os_utils/external.py","conda_build/os_utils/liefldd.py")}
    with TemporaryDirectory(prefix="patchelf-conda-compare-") as temp:
        work=Path(temp)/"pair"
        for label,native in (("candidate",candidate),("reference",reference)):
            work.mkdir()
            result["profiles"][label]=one(work,native,installer)
            shutil.rmtree(work)
    ref=result["upstream_cpp_and_tests"]
    result["reference_source"]={n:hashlib.sha256(subprocess.check_output(["git","-C",REPO,"show",ref+":src/"+n])).hexdigest()
                                for n in ("patchelf.cc","patchelf.h","elf.h")}
    result["reference_compile"]=["c++","-std=c++17","-O0","-D_FILE_OFFSET_BITS=64","<private>/cpp/patchelf.cc","-o","<private>/upstream"]
    released=REPO/"research/compact-editor/resolution-note/repeat/direct-folded-resolver.json"
    direct=json.loads(released.read_text())
    assert digest(candidate)==direct["editor_sha256"] and direct["commit"]==result["source_commit"]
    result["candidate_cold_build"]={"file":str(released.relative_to(REPO)),"sha256":digest(released)}
    historical=HERE.parent.parent/"strip-70333467d/ecosystem.json.gz"
    with gzip.open(historical,"rt") as f:
        assert result["conda_build_source"]==json.load(f)["conda_build"]["installed_source_sha256"]
    a,b=result["profiles"].values()
    assert a["file_sha256"]==b["file_sha256"]
    assert all(x[3]==0 and x[1]==y[1] and x[2]==y[2] for x,y in zip(sorted(a["calls"]),sorted(b["calls"]),strict=True))
    assert a["processes"]==b["processes"] and a["public"]==b["public"]
    assert {Path(args[-1]).name:h for args,h,_,_ in a["calls"] if args[0]=="--print-rpath"}=={Path(args[-1]).name:h for args,h,_,_ in b["calls"] if args[0]=="--print-rpath"}
    destination.write_bytes(gzip.compress((json.dumps(result,sort_keys=True,indent=2)+"\n").encode(),mtime=0))
