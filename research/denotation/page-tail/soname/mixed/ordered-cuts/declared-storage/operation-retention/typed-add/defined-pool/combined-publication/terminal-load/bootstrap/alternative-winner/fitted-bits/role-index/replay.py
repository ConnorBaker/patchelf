"""Compare the same normal callers using the parent bootstrap/build.py flat 15113183 VM."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import gzip
import hashlib
import json
import os
from pathlib import Path
import runpy
import struct
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
BOOTSTRAP = HERE.parents[2]
MODULE = "Patchelf.Elf.MappedPathSet"
def digest(b):
    return hashlib.sha256(b).hexdigest()

def build(repo, base, work):
    spec = json.loads(gzip.decompress((BOOTSTRAP/"bindings.json.gz").read_bytes()))
    modules = spec["modules"]
    old = json.loads((base/"built.json").read_text())
    assert old["source"] == spec["source"] and set(old["facets"]) == set(modules)
    changed = {MODULE}
    for _ in modules:
        changed.update(k for k, v in modules.items() if changed.intersection(v["direct"]))
    assert len(changed) == 18
    src, out = work/"src", work/"variant"
    src.mkdir()
    out.mkdir()
    def git(path):
        return subprocess.check_output(["git", "-C", repo, "show", spec["source"]+":"+path])
    (work/"version").write_bytes(git("version"))
    for name, facets in old["facets"].items():
        for ext, expected in facets.items():
            f = Path(name.replace(".", "/")+ext)
            source = base/"lib"/f
            assert digest(source.read_bytes()) == expected
            if name not in changed:
                (out/f).parent.mkdir(parents=True, exist_ok=True)
                (out/f).symlink_to(source)
    source_file = src/"lean/Patchelf/Elf/MappedPathSet.lean"
    source_file.parent.mkdir(parents=True)
    source_file.write_bytes(git("lean/Patchelf/Elf/MappedPathSet.lean"))
    subprocess.run(["patch", "-s", "-p1", "-i", HERE/"exact.patch"], cwd=src, check=True)
    env = os.environ | {"LEAN_PATH": str(out)}
    remaining = set(changed)
    records = {}
    while remaining:
        ready = sorted(k for k in remaining if not remaining.intersection(modules[k]["direct"]))
        assert ready
        for k in ready:
            f = Path(k.replace(".", "/")+".lean")
            real = git("lean/"+str(f))
            assert digest(real) == modules[k]["source"]
            body = source_file.read_bytes() if k == MODULE else real
            (src/f).parent.mkdir(parents=True, exist_ok=True)
            (src/f).write_bytes(body)
            obj = (out/f).with_suffix(".olean")
            obj.parent.mkdir(parents=True, exist_ok=True)
            subprocess.run(["lean","-DwarningAsError=true","-DmaxHeartbeats=200000","-o",obj,f],
                           env=env,cwd=src,check=True)
            deps = subprocess.check_output(["lean","--deps",f], cwd=src,env=env,text=True).splitlines()
            expect = {str(out/(d.replace(".","/")+".olean")) for d in modules[k]["direct"]}
            assert {d for d in deps if Path(d).is_relative_to(out)} == expect
            records[k] = {"source":digest(body), "imports":sorted(modules[k]["direct"]),
                          "facets":{ext:digest((out/f).with_suffix(ext).read_bytes()) for ext in old["facets"][k]}}
            remaining.remove(k)
    frozen, _ = json.loads(gzip.decompress((HERE/"rebound.json.gz").read_bytes()))
    assert records == frozen
    subprocess.run(["leanchecker",MODULE], env=env,cwd=src,check=True)
    return out

def controls(work):
    source = runpy.run_path(str(HERE.parents[1]/"replay.py"))["generate"](work).read_bytes()
    for name, index in [("separate", 16), ("shared", 31)]:
        b = bytearray(source)
        assert b[328:341] == b"libsample.so\0"
        b[328:341] = b"riginal/long\0"
        struct.pack_into("<Q", b, 416, index)
        f = work/name
        f.write_bytes(b)
        f.chmod(0o755)
    research = next(p for p in HERE.parents if p.name == "research")
    fixtures = research/"production-cli-parity/path-version-needs/fitting-source-choice/mode-source/checked/debug-public/fixtures"
    prefix, needed = b"$ORIGIN/providers:", b"libhiapi.so"
    for family in ["canonical","matching-link"]:
        base = bytearray(gzip.decompress((fixtures/(family+".so.gz")).read_bytes()))
        assert base[0xa00+31:0xa00+43] == needed+b"\0"
        begin = 0xa00+69
        end = base.index(0,begin)
        assert end-begin == 86
        base[begin:end] = prefix+b"z"*(86-len(prefix)-len(needed))+needed
        for linked in [31,144]:
            for mapped in [31,144]:
                b = bytearray(base)
                struct.pack_into("<Q",b,0x20008,linked)
                struct.pack_into("<Q",b,0x30008,mapped)
                (work/f"{family}-{linked}-{mapped}").write_bytes(b)
                if mapped == 31:
                    (work/(family+("-separate" if linked == 31 else "-shared"))).write_bytes(b)
    return (prefix+b"q"*(82-len(prefix))).decode()

def compare(work, base, new):
    version = controls(work)
    files = ["separate", "shared", "canonical-separate", "canonical-shared", "matching-link-separate", "matching-link-shared"]
    items = [(tier,prefix,case,label,raw,mode) for tier,prefix in [("lib",base/"lib"),("variant",new)]
             for case in files for label,raw in ([("long","abCdef"),("short","x")] if case in files[:2] else [("version",version)])
             for mode in ["slot","exclusive","prefer","ordinary"]]
    def execute(item):
        tier,prefix,case,label,request,mode = item
        dest = work/(".".join([tier,case,label,mode]))
        result = subprocess.run(["lean","--run",HERE/"Normal.lean",mode,work/case,request,dest],
                                env=os.environ|{"LEAN_PATH":str(prefix)},capture_output=True,text=True,timeout=60)
        row = dict(tier=tier,case=case,request=request,mode=mode,rc=result.returncode,stdout=result.stdout,stderr=result.stderr)
        if dest.is_file():
            b = dest.read_bytes()
            row.update(size=len(b),sha256=digest(b))
            if case in files[:2]:
                dest.chmod(0o755)
                row["exit"] = subprocess.run([dest],timeout=5).returncode
        return row
    with ThreadPoolExecutor(4) as pool:
        rows = list(pool.map(execute,items))
    assert rows == json.loads(gzip.decompress((HERE/"results.json.gz").read_bytes()))
    for tag in [0x6ffffefa,0x6ffffefb,0x6ffffefc,0x7ffffffd,0x7fffffff]:
        for layout in ["separate","shared"]:
            data = bytearray((work/layout).read_bytes())
            struct.pack_into("<Q",data,0x198,tag)
            (work/f"{tag:x}-{layout}").write_bytes(data)
    expected = json.loads(gzip.decompress((HERE/"extensions.json.gz").read_bytes()))
    def extension(row):
        t, layout, mode = row[:3]
        name = f"{int(t,16):x}-{layout}"
        result = execute(("variant",new,name,"extension","abCdef",mode))
        return [t,layout,mode,result["rc"],result["stdout"],result["stderr"]]
    with ThreadPoolExecutor(4) as pool:
        assert list(pool.map(extension,expected)) == expected
    matrix = json.loads(gzip.decompress((HERE/"matrix.json.gz").read_bytes()))
    def matrix_case(row):
        name,mode = row[:2]
        result = execute(("variant",new,name,"roles",version,mode))
        return [name,mode,result["rc"],result["stdout"],result["stderr"]]
    with ThreadPoolExecutor(4) as pool:
        assert list(pool.map(matrix_case,matrix)) == matrix
    elected = subprocess.check_output(["lean","--run",HERE/"Roles.lean",*files[2:]],
                                      cwd=work,env=os.environ|{"LEAN_PATH":str(new)},text=True)
    assert elected == (HERE/"roles.txt").read_text()
    theory = work/"Overlap.lean"
    theory.write_bytes((HERE/"Overlap.lean").read_bytes())
    env = os.environ|{"LEAN_PATH":str(work)+":"+str(new)}
    audit = subprocess.check_output(["lean","-DwarningAsError=true","-DmaxHeartbeats=200000","-o","Overlap.olean","Overlap.lean"],cwd=work,env=env,text=True)
    assert audit.strip().endswith("[propext, Classical.choice, Quot.sound]")
    subprocess.run(["leanchecker","Overlap"],cwd=work,env=env,check=True)
    print("Matched 64 typed, preferred and normal observations, 20 extension controls, 16 role combinations, all elected tables and the window theorem.")

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repo",type=Path)
    parser.add_argument("base",type=Path,help="bootstrap/build.py directory with lib and built.json")
    a = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="source-string-offsets-") as temp:
        work = Path(temp)
        compare(work,a.base.resolve(),build(a.repo.resolve(),a.base.resolve(),work))
