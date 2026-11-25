"""Read the same active and compiled-in DYNAMIC tables after composing two first insertions."""
import argparse
import ast
import io
import hashlib
import json
import os
from pathlib import Path
import runpy
import shutil
import struct
import subprocess
import tarfile
import tempfile

HERE = Path(__file__).resolve().parent
prior = runpy.run_path(str(HERE.parent / "interaction.py"))
helpers, moved = prior["helpers"], prior["moved"]
source = helpers["s"]
sdk = source["h"]["SDK"]
env = os.environ | {"PATH": str(sdk) + ":" + os.environ["PATH"]}


def native(work, demand):
    work.mkdir()
    if demand:
        helpers["build"](work, True)
    else:
        archive = subprocess.check_output(["git", "archive", source["release"], "editor"], cwd=source["ROOT"])
        with tarfile.open(fileobj=io.BytesIO(archive)) as files:
            files.extractall(work, filter="data")
    editor = work / "editor"
    subprocess.run(["patch", "-s", "-p1", "-i", HERE / "page-access.patch"], cwd=editor, check=True)
    subprocess.run(["lake", "build", "patchelf"], cwd=editor, env=env, check=True, stdout=subprocess.PIPE)
    return editor / ".lake/build/bin/patchelf"


def enroll(src, dest, filename):
    data = bytearray(src.read_bytes())
    owner, rows = helpers["table"](src)
    i, = [i for i, (tag, _) in enumerate(rows) if tag == 21]
    address = owner[3] + 16*i + 8
    _, _, _, sections = helpers["directory"](data)
    dyn, = [i for i, s in sections if s[1] == 6]
    syms, = [s for _, s in sections if s[1] == 2]
    strs = dict(sections)[syms[6]]
    slots = []
    for at in range(syms[4], syms[4]+syms[5], syms[9]):
        n, info, _, _, _, _ = struct.unpack_from("<IBBHQQ", data, at)
        if info == 4 and data[strs[4]+n:].split(b"\0", 1)[0] == filename:
            slots.append(at)
    at, = slots
    struct.pack_into("<BBHQQ", data, at+4, 1, 0, dyn, address, 8)
    dest.write_bytes(data)
    dest.chmod(0o755)
    return address


def readers(work, out, original, search=None):
    bases = [helpers["table"](f)[0][3] for f in [original, out]]
    cmd = work / "read.gdb"
    cmd.write_text("""start
python
import gdb, struct
def rows(base):
    inf = gdb.selected_inferior()
    result = {}
    for i in range(96):
        tag, value = struct.unpack("<QQ", inf.read_memory(base + 16*i, 16))
        if not tag:
            return [29 in result, result.get(0x6ffffffb, 0), bool(result.get(21, 0))]
        result[tag] = value
    raise ValueError("unterminated table")
""" + f'print("SUBSCRIBED", list(map(rows, {bases})))\nend\n')
    p = moved.run("gdb", "-nx", "-batch", "-iex", "set debuginfod enabled off", "-ex",
                  "set disable-randomization off", "-ex", "set environment LD_LIBRARY_PATH " + (search or helpers["libdir"]),
                  "-x", cmd, "--args", out, env=moved.FIXED)
    record, = [line.removeprefix("SUBSCRIBED ") for line in p.stdout.decode().splitlines() if line.startswith("SUBSCRIBED ")]
    return ast.literal_eval(record)


def cost(exe):
    src = exe.parents[3]
    linked = source["native_cost"](exe)["project_sources"]
    runtime = {src / f for f in linked}
    product = set((src/"Editor").rglob("*.lean")) | {src/"Main.lean"}
    audit = src/"proofs/Audit.lean"
    parts = dict(ordinary=runtime, product_proofs=product-runtime, cpp=[src/"Editor/output.cpp"],
                 proof_clients=set((src/"proofs").glob("*.lean"))-{audit}, lake=[src/"lakefile.lean"],
                 proof_support=[audit]+[src/"proofs"/f for f in ("check","lakefile.toml","lake-manifest.json")])
    measures = {key:[sum(len(p.read_bytes().splitlines()) for p in paths), sum(p.stat().st_size for p in paths)]
                for key,paths in parts.items()}
    return {"sha256": moved.sha(exe), "lines_bytes":measures, "total":list(map(sum, zip(*measures.values())))}


def gnu_controls(work, demand):
    old = runpy.run_path(str(HERE.parent/"public/check.py"))
    workspace = work/"gnu"
    (workspace/"lib").mkdir(parents=True)
    so = old["SONAME"]
    (workspace/"provider.c").write_text("int call(void){return 73;}\n")
    moved.run("cc","-nostdlib","-shared","-fPIC","-Wl,-soname,"+so,"provider.c","-o",workspace/"lib"/so,cwd=workspace)
    records = {}
    for spare in [1,4]:
        result = old["gnu"](workspace,{"release":helpers["baseline"](),"candidate":demand},spare)
        assert result["release"] == result["candidate"]
        records[spare] = {"original":result["original"]["file"], "commands":sorted(result["release"]),
                          "readings":hashlib.sha256(json.dumps(result["release"],sort_keys=True).encode()).hexdigest()}
    return records


def check(work, fixtures, release, demand, proof_env):
    install = work/"prefix"
    shutil.copytree(fixtures/"installed", install, ignore=shutil.ignore_patterns("bin"))
    (install/"bin").mkdir()
    first, out = [install/"bin"/f for f in ("first","app")]
    result = {"permission_change_on": {"release":cost(release), "demand":cost(demand)}, "cases":{}}
    for name, filename in [("vexe", b"vexe.c"), ("zlib-first", b"compress-client.c")]:
        src = fixtures/name
        request = source["path"] if name=="vexe" else moved.REQUESTED
        path, flag = ["--set-rpath",request], ["--no-default-lib"]
        marked = work/(name+"-enrolled")
        cases = {"source":moved.sha(src), "enrolled_address":enroll(src,marked,filename), "enrolled_source":moved.sha(marked)}
        def permissions(file):
            probe = subprocess.check_output([sdk/"lean","--run","PageAccess.lean",file],cwd=work,env=proof_env,text=True)
            return [line.split() for line in probe.splitlines()]

        access = permissions(src)
        assert access == [[str(q),str(q==4096).lower(),str(q!=4096).lower()] for q in (4096,8192,16384,32768,65536)]
        cases["pages_readonly_writable"] = access
        for args in [path,flag,path+flag,flag+path]:
            assert not prior["invoke"](release,src,out,args)
        for label, steps in [("combined",[path+flag]), ("reverse_argv",[flag+path]),
                             ("path_first",[path,flag]), ("flag_first",[flag,path])]:
            for original in [src, marked]:
                current = original
                for i, args in enumerate(steps):
                    target = out if i+1==len(steps) else first
                    ok = prior["invoke"](demand,current,target,args)
                    assert ok == (original==src or target==first)
                    if ok and target==first:
                        observed = prior["observe"](fixtures,original,target,request,args==path,args==flag)
                        assert observed["original_debug_slot_live"] == 1
                        if original==src:
                            # The corrected released mover alone handles the exact demand first output.
                            assert prior["invoke"](release,target,out,steps[1])
                            baseline = moved.sha(out)
                    current = target
                if original==src:
                    assert permissions(out)==access
                    observed = prior["observe"](fixtures,src,out,request,True,True)
                    assert observed["original_debug_slot_live"] == 0
                    if len(steps)==2:
                        assert moved.sha(out)==baseline
                    old, active = readers(work,out,src)
                    assert old == ([False,2048,False] if label=="flag_first" else [True,0,False])
                    assert active == [True,2048,True]
                    if name=="zlib-first":
                        prior["debugger_provider"](out,install/"lib"/helpers["installed"].SONAME)
                    cases[label] = {"file":moved.sha(out), "compiled":old, "elected":active, **observed}
        result["cases"][name] = cases
    result["gnu"] = gnu_controls(work, demand)
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--loan", type=Path, help="prepared fixtures and corrected release/ and demand/ trees")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="patchelf-worlds-") as temp:
        work = Path(temp)
        if args.loan:
            fixtures = args.loan.resolve()
            release,demand = [fixtures/n/"editor/.lake/build/bin/patchelf" for n in ("release","demand")]
        else:
            fixtures = work/"fixtures"
            fixtures.mkdir()
            helpers["prepare"](fixtures)
            release, demand = [native(work/n,n=="demand") for n in ("release","demand")]
            subprocess.run(["python3","-B",HERE/"audit.py",demand.parents[3]],check=True,stdout=subprocess.PIPE)
        proof_env = env | {"LEAN_PATH":os.pathsep.join(map(str, (work, demand.parents[3]/".lake/build/lib/lean",
                                                          source["ROOT"]/"editor/proofs/.lake/packages/batteries/.lake/build/lib/lean")))}
        shutil.copyfile(HERE/"PageAccess.lean",work/"PageAccess.lean")
        subprocess.run([sdk/"lean","-DwarningAsError=true","-o","PageAccess.olean","PageAccess.lean"],cwd=work,env=proof_env,check=True)
        subprocess.run([sdk/"leanchecker","--fresh","PageAccess"],cwd=work,env=proof_env,check=True)
        print(json.dumps(check(work,fixtures,release,demand,proof_env),indent=2))
