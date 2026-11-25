"""Compare a uniform placement and a placement determined by the requested observation."""
import argparse
import atexit
from functools import cache
import io
import tarfile
import json
from pathlib import Path
import os
import re
import runpy
import shutil
import subprocess
import struct
import tempfile

HERE = Path(__file__).resolve().parent
build = runpy.run_path(str(HERE / "build.py"))["build"]
roles = runpy.run_path(str(HERE.parents[1] / "first-runpath/joint/roles/check.py"))
s, joint, moved, installed = [roles[k] for k in ("source","joint","moved","installed")]
run, directory = moved.run, s["h"]["directory"]
@cache
def baseline():
    """Use the exact release against which these experiments were recorded."""
    expected = "d160ac2ff808dd47273e18d65409895503c7b448de7ddc5756aa704ff937f3ff"
    native = Path("editor/.lake/build/bin/patchelf")
    current = s["ROOT"] / native
    if current.is_file() and moved.sha(current) == expected:
        return current
    scratch = tempfile.TemporaryDirectory(prefix="patchelf-first-insertion-reference-")
    atexit.register(scratch.cleanup)
    work = Path(scratch.name)
    snapshot = subprocess.check_output(["git", "archive", s["release"], "editor"], cwd=s["ROOT"])
    with tarfile.open(fileobj=io.BytesIO(snapshot)) as files:
        files.extractall(work, filter="data")
    env = os.environ | {"PATH": str(s["h"]["SDK"]) + ":" + os.environ["PATH"]}
    subprocess.run(["lake", "build", "patchelf"], cwd=work/"editor", env=env, check=True, stdout=subprocess.DEVNULL)
    assert moved.sha(work/native) == expected
    return work/native

FLAGS, NODEFLIB = 0x6ffffffb, 2048
libdir = "/lib/aarch64-linux-gnu"


def table(f):
    data = f.read_bytes()
    _, _, ps, _ = directory(data)
    owner, = [p for _,p in ps if p[0] == 2]
    rows = list(struct.iter_unpack("<QQ",data[owner[2]:owner[2]+owner[5]]))
    return owner, rows[:next(i for i,(t,_) in enumerate(rows) if t == 0)+1]


def change(source, dest, offset, value):
    data = bytearray(source.read_bytes())
    struct.pack_into("<Q",data,offset,value)
    dest.write_bytes(data)
    dest.chmod(0o755)


def mutate(w):
    original = w/"vexe"
    owner, rows = table(original)
    idx, = [i for i,(tag,_) in enumerate(rows) if tag == 21]
    change(original,w/"without-debug",owner[2]+idx*16,24)
    existing = w/"existing-flags"
    change(original,existing,owner[2]+idx*16,FLAGS)
    change(existing,existing,owner[2]+idx*16+8,1)
    _, shoff, _, secs = directory(original.read_bytes())
    i, = [i for i,sec in secs if sec[1] == 3 and sec[3] == dict(rows)[5]]
    assert dict(rows)[5]%32 == 0
    change(original,w/"aligned-dynstr",shoff+64*i+48,32)
    run("cc","-O0","-no-pie","-fno-pie","-fuse-ld=lld","-rdynamic","vexe.c","-o","unversioned-exe",cwd=w)


def enroll_byte(src, dest):
    owner, rows = table(src)
    i, = [i for i,(tag,_) in enumerate(rows) if tag in (13,21)]
    byte = owner[3]+16*i+8+5
    data = bytearray(src.read_bytes())
    assert data[owner[2]+16*i+8+5] == 0
    _,_,_,secs = directory(data)
    d, = [i for i,s in secs if s[1] == 6]
    sym, = [s for _,s in secs if s[1] == 2]
    strings = dict(secs)[sym[6]]
    found = []
    for pos in range(sym[4],sym[4]+sym[5],sym[9]):
        name, info, _, _, _, _ = struct.unpack_from("<IBBHQQ",data,pos)
        if info == 4 and data[strings[4]+name:].split(b"\0",1)[0] == b"vexe.c":
            found.append(pos)
    pos, = found
    struct.pack_into("<BBHQQ",data,pos+4,1,0,d,byte,1)
    dest.write_bytes(data)
    dest.chmod(0o755)
    return byte


def prepare(w):
    moved.build(w)
    installed.installed(w, {"lean":moved.LEAN,"upstream":w/"upstream"}, moved.OLD, moved.REQUESTED, moved.live, moved.write)
    run("cc","-shared","-fPIC","-Wall","-Werror",s["PRIOR"]/"readers/arrays.c","-o",w/"arrays.so")


def attempt(exe, src, dest, args):
    dest.write_bytes(b"untouched destination")
    p = run(exe,*args,"--output",dest,src,check=False)
    if p.returncode:
        assert p.returncode == 1 and dest.read_bytes() == b"untouched destination"
        return {"error":p.stderr.decode().strip()}
    dest.chmod(0o755)
    return {"file":moved.sha(dest)}


def inspect(exe, file, *args):
    sdk = s["h"]["SDK"]
    env = moved.FIXED | {"LEAN_PATH":str(exe.parents[3]/".lake/build/lib/lean")}
    return run(sdk/"lean","--run",HERE/"Inspect.lean",file,*args,env=env).stdout.decode().strip()


def check(w, exe, name):
    original, out = w/"vexe", w/"out"
    result = {"native":s["native_cost"](exe),"numeric":{},"alignment":{},"package":{},"official":{}}
    for src, tag, cmd in [(original,FLAGS,"--no-default-lib"),(w/"without-debug",21,"--add-debug-tag")]:
        assert run(src,env=moved.FIXED).stdout == b"42"
        owner, old = table(src)
        assert tag not in dict(old) and 13 in dict(old)
        refused = attempt(baseline(),src,out,[cmd])
        assert "error" in refused
        edit = attempt(exe,src,out,[cmd])
        elected, fresh = table(out)
        assert len(old) == len(fresh) and dict(fresh)[tag] == (NODEFLIB if tag == FLAGS else 0)
        assert all(t != 13 for t,_ in fresh)
        assert [int(inspect(exe,f,"rows")) for f in (src,out)] == [len(old),len(fresh)]
        env = moved.FIXED.copy()
        ordinary = run(out,env=env,check=False)
        if tag == FLAGS:
            assert ordinary.returncode == 127 and b"libc.so.6" in ordinary.stderr
            env |= {"LD_LIBRARY_PATH":libdir}
        assert run(out,env=env).stdout == b"42"
        i, = [i for i,(t,_) in enumerate(old) if t == (21 if tag == FLAGS else 13)]
        slot = owner[3]+16*i+8
        proc = run(out,env=env | {"LD_PRELOAD":str(w/"live.so"),"ORIGINAL_DEBUG_SLOT":str(slot),
                                  "ORIGINAL_INIT_SLOT":str(dict(old)[25])})
        fields = {k:int(v) for k,v in re.findall(r"([a-z_]+)=(\d+)",proc.stderr.decode())}
        assert fields["debug"] == slot and fields["live"] == fields["same_debug"] == 1 and fields["value"] == 42
        same = attempt(exe,out,w/"again",[cmd])
        assert same == edit
        result["numeric"][cmd] = edit | {"source":moved.sha(src),"released":refused,"rows":[len(old),len(fresh)],
            "source_tag":old[i][0],"debug_slot":slot,"active_debug":fields["live"],"source_debug_slot_live":fields["same_debug"],
            "verdef":[moved.versions(src),moved.versions(out)],"pool":[dict(old)[5],dict(fresh)[5]],
            "loader_status":ordinary.returncode,"explicit_libc_stdout":proc.stdout.decode(),"second_call_identical":True}
    src = w/"without-debug"
    out_unenrolled = w/"no-debug-output"
    assert "file" in attempt(exe,src,out_unenrolled,["--add-debug-tag"])
    marked, constructed = w/"observed-input",w/"observed-output"
    address = enroll_byte(src,marked)
    assert enroll_byte(out_unenrolled,constructed) == address
    run("cc","-shared","-fPIC","-Wall","-Werror",HERE/"startup-byte.c","-o",w/"byte.so")
    env = moved.FIXED | {"LD_PRELOAD":str(w/"byte.so"),"ELF_OBSERVED_BYTE":str(address)}
    before,after = [run(file,env=env) for file in (marked,constructed)]
    assert before.stdout == after.stdout == b"42" and int(before.stderr) == 0 and int(after.stderr) != 0
    rejection = attempt(exe,marked,out,["--add-debug-tag"])
    assert "error" in rejection and inspect(exe,marked,"debug","") == "observed DEBUG publication"
    result["startup_byte"] = {"source":moved.sha(marked),"without_enrollment_when_edited":moved.sha(constructed),
                              "address":address,"file_values":[0,0],"source_process_value":0,"constructed_process_byte_nonzero":True,
                              "ordinary_edit_with_enrollment":rejection}
    src = w/"existing-flags"
    assert dict(table(src)[1])[FLAGS] == 1 and run(src,env=moved.FIXED).stdout == b"42"
    released = attempt(baseline(),src,w/"release-out",["--no-default-lib"])
    prior = attempt(exe,src,out,["--no-default-lib"])
    assert "file" in prior and prior == released
    _, old = table(src)
    _, now = table(out)
    assert now == [(tag,value | NODEFLIB if tag == FLAGS else value) for tag,value in old]
    assert run(out,env=moved.FIXED,check=False).returncode == 127
    assert run(out,env=moved.FIXED | {"LD_LIBRARY_PATH":libdir}).stdout == b"42"
    result["existing_flags"] = prior | {"source":moved.sha(src),"flags1":[1,2049],"identical_to_released":True}
    callbacks = runpy.run_path(str(HERE.parents[1] / "first-runpath/joint/callbacks/check.py"))
    cases = {}
    for priority, trace in [(202,"BHML"),(404,"BMHL")]:
        guest = callbacks["build"](w,priority)
        assert run(guest,env=moved.FIXED).stdout.decode() == trace
        edit = attempt(exe,guest,out,["--no-default-lib"])
        assert "file" in edit
        with_libc = moved.FIXED | {"LD_LIBRARY_PATH":libdir}
        assert run(out,env=moved.FIXED,check=False).returncode == 127
        assert run(out,env=with_libc).stdout.decode() == trace
        views = [run(f,"--view",env=with_libc).stdout.decode() for f in (guest,out)]
        assert views == ["1/3 "+trace,"0/4 "+trace]
        cases[trace] = edit | {"source":moved.sha(guest),"views":views}
    result["numeric_shutdown"] = cases
    for src in (w/"aligned-dynstr",w/"unversioned-exe"):
        assert run(src,env=moved.FIXED).stdout == b"42"
        cases = {}
        for label,args in [("num",["--no-default-lib"]),("resident",["--set-rpath","libc.so.6"]),("new",["--set-rpath",s["path"]])]:
            got = attempt(exe,src,out,args)
            if "file" in got:
                env = moved.FIXED | ({"LD_LIBRARY_PATH":libdir} if label=="num" else {})
                assert run(out,env=env).stdout == b"42"
                if label != "num":
                    assert run(exe,"--print-rpath",out).stdout == (args[1]+"\n").encode()
                got["pool"] = [dict(table(f)[1])[5] for f in (src,out)]
            got["direct_realization"] = inspect(exe,src,"flag" if label=="num" else "name","" if label=="num" else args[1])
            got["released"] = attempt(baseline(),src,w/"release-out",args)
            cases[label] = got
        result["alignment"][src.name] = {"source":moved.sha(src),"cases":cases}
    for force in (False,True):
        role = "rpath" if force else "runpath"
        edit = roles["insert"](exe,original,out,s["path"],force)
        before,after = [joint["observations"](w,original,f,moved.FIXED) for f in (original,out)]
        joint["retained"](before,after,True)
        result["official"][role] = edit | {"stdout":after["stdout"],"verdef":[moved.versions(original),moved.versions(out)]}
        result["package"][role] = roles["package_case"](w,exe,name+"-"+role,force,True)
    d = w/("script-"+name)
    d.mkdir()
    script = d/"verdef-relocate.sh"
    script.write_bytes(run("git","-C",moved.REPO,"show",moved.SHA+":tests/verdef-relocate.sh").stdout)
    script.chmod(0o755)
    p = run(script,cwd=d,env=moved.FIXED | {"PATCHELF":str(exe)},check=False)
    result["script"] = {"status":p.returncode,"stdout":p.stdout.decode().splitlines(),"stderr":p.stderr.decode().splitlines()}
    assert p.returncode == (0 if name == "uniform" else 77)
    assert any("linker 'lld'" in line for line in result["script"]["stdout"])
    result["native"]["lean_bytes"] = sum((exe.parents[3]/f).stat().st_size for f in result["native"]["project_sources"])
    sdk = s["h"]["SDK"]
    env = os.environ | {"PATH":str(sdk)+":"+os.environ["PATH"], "LEAN_PATH":str(exe.parents[3]/".lake/build/lib/lean")}
    artifact = w/("proof-"+name)
    artifact.mkdir()
    shutil.copyfile(HERE/"RowCount.lean",artifact/"RowCount.lean")
    env["LEAN_PATH"] += ":"+str(artifact)
    subprocess.run([sdk/"lean","-DwarningAsError=true","-o","RowCount.olean","RowCount.lean"],cwd=artifact,env=env,check=True)
    subprocess.run([sdk/"leanchecker","--fresh","RowCount"],cwd=artifact,env=env,check=True)
    result["row_length_lemmas"] = 2
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--natives", nargs=2,type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="patchelf-row-resource-") as tmp:
        w = Path(tmp)
        if args.natives:
            exes = [e.resolve(strict=True) for e in args.natives]
        else:
            exes = []
            for name,demand in [("uniform",False),("demand",True)]:
                b = w/name
                b.mkdir()
                exes.append(build(b,demand))
        prepare(w)
        mutate(w)
        print(json.dumps({k:check(w,e,k) for k,e in zip(("uniform","demand"),exes)},indent=2))
