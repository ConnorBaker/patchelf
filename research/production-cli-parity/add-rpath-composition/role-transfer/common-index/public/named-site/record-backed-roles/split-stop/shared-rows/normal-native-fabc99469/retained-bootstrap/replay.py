"""Replay default Main, explicit package enrollment, old native, and ordinary Linux/glibc consumers."""
import argparse
import gzip
import hashlib
import importlib.util
import json
import os
import resource
import shutil
import struct
import subprocess as sp
import sys
import tarfile
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
RESEARCH = next(p for p in HERE.parents if p.name == "research")
COMMON = RESEARCH / "production-cli-parity/add-rpath-composition/role-transfer/common-index/public"
EARLIER = COMMON / "normal-native-b606a959d/loader-entry/replay.py"
spec = importlib.util.spec_from_file_location("old", EARLIER)
old = importlib.util.module_from_spec(spec)
sys.dont_write_bytecode = True
spec.loader.exec_module(old)
SOURCE = Path("/nix/store/nhphqkv18x8fpf3flz0bsm1h554pawn7-glibc-2.44-57/lib/ld-linux-aarch64.so.1")
BASH = Path("/nix/store/czx7cscpnqqmc9nwmbpnv2zcvck64mmf-bash-5.3p20/bin/bash")
LIBZ = Path("/usr/lib/aarch64-linux-gnu/libz.so.1.3")
ARG = "$ORIGIN/../lib"
DEFAULT = "main"
SHA = "4b6a59eaf0af2b92e280c37d9685d3448d14c59577f272c95f28b84d2454c0b6"


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def kernel_guest(data, loader, dest):
    name = os.fsencode(loader)
    original = os.fsencode(SOURCE) + b"\0"
    assert data.count(original) == 1 and len(name) < len(original)
    dest.write_bytes(data.replace(original, name.ljust(len(original), b"\0")))
    dest.chmod(0o755)


def make(d):
    data = SOURCE.read_bytes()
    private = d / "rename"
    private.write_bytes(data)
    private.chmod(0o755)
    # Change only st_info of local _dl_start, leaving its instructions and actual entry intact.
    h = old.u64(data, 40)
    size, count = struct.unpack_from("<HH", data, 58)
    headers = [struct.unpack_from("<IIQQQQIIQQ", data, h+i*size) for i in range(count)]
    tab, = [s for s in headers if s[1] == 2]
    names = headers[tab[6]]
    strings = data[names[4]:names[4]+names[5]]
    pos, = [i+4 for i in range(tab[4], tab[4]+tab[5], tab[9])
            if strings[struct.unpack_from("<I", data, i)[0]:].startswith(b"_dl_start\0")]
    assert data[pos] == 2
    (d/"no-anchor").write_bytes(old.altered(data, (pos, b"\0")))
    sp.run(["objcopy", "--strip-all", SOURCE, d/"stripped"], check=True)
    writable = next(h for h in (struct.unpack_from("<IIQQQQQQ",data,64+i*56) for i in range(7))
                    if h[0] == 1 and h[1] == 6)
    begin, end = writable[2]//4096*4096, writable[2]
    assert set(data[begin:end]) == {0}
    (d/"occupied").write_bytes(old.altered(data, (begin, b"\xa5"*(end-begin))))
    # MOV X29,XZR also sets X29 to zero. Its instruction encoding differs from MOV X29,#0.
    entry = old.u64(data,24)
    assert struct.unpack_from("<I",data,entry+4)[0] == 0xd280001d
    (d/"other-code").write_bytes(old.altered(data,(entry+4,struct.pack("<I",0xaa1f03fd))))
    for name,c in json.loads((HERE/"routing-fixtures.json").read_text()).items():
        (d/name).write_bytes(old.altered(data,*[(i,bytes.fromhex(x)) for i,x in c["edits"]]))
        assert sha(d/name)==c["sha"]
        (d/name).chmod(0o755)
    for n in ("no-anchor","stripped","occupied","other-code"):
        (d/n).chmod(0o755)
    fixtures, = RESEARCH.rglob("independent-bootstrap/inputs.tar.xz")
    with tarfile.open(fixtures) as ar:
        for item in ("policy0","policy1"):
            (d/item).write_bytes(ar.extractfile(item).read())
            (d/item).chmod(0o755)
    return {"no-anchor-byte": pos, "occupied-range": [begin,end]}


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("lean",type=Path)
    parser.add_argument("prefix",type=Path)
    parser.add_argument("native",type=Path)
    args=parser.parse_args()
    assert sha(args.native) == SHA and sha(SOURCE) == "564e872167ba513129451a5b2d000fdd001c2db92cb9ddfd213473e2db5cc7e1"
    resource.setrlimit(resource.RLIMIT_CORE,(0,0))
    with tempfile.TemporaryDirectory(prefix="elf-pref-") as name:
        d=Path(name)
        source_controls=make(d)
        sp.run(["cc","-std=c11","-Wall","-Wextra","-Werror","-O2","-Wl,--build-id=none",
                "-Wl,--disable-new-dtags,-rpath,"+str(SOURCE.parent),"-Wl,--dynamic-linker,"+str(SOURCE),
                HERE/"live.c","-o",d/"guest-live"],check=True)
        guest=(d/"guest-live").read_bytes()
        (d/"relocated").mkdir()
        results={}
        def edit(label, method, source, arg=ARG, sentinel=False):
            out=d/"relocated"/label
            if sentinel: out.write_bytes(b"unmodified sentinel");out.chmod(0o640)
            if method=="native": command=[args.native]
            elif method==DEFAULT: command=[args.lean,"--run",HERE/"Run.lean"]
            else: command=[args.lean,"--run",HERE/"Enrolled.lean",method]
            run=sp.run([*command,"--add-rpath",arg,"--output",out,source],capture_output=True,text=True,
                       env=dict(old.ENV,LEAN_PATH=str(args.prefix)),timeout=45)
            results[label]={"method":method,"source":sha(source),"arg":arg,"rc":run.returncode,
                            "error":run.stderr.replace(str(d),"TMP"),"output":sha(out) if out.exists() else None,
                            "mode": oct(out.stat().st_mode&0o777) if out.exists() else None}
            return out
        def observe(label, file):
            item=results.setdefault(label,{"source":sha(file)})
            item["file"]=old.declared(file.read_bytes())
            item["workloads"]={k:[v[0],v[1].splitlines()[0] if v[1] and k!="list" else "",
                                  v[2].splitlines()[0] if v[2] else ""] for k,v in old.package(file,BASH,SOURCE).items()}
            kernel_guest(guest,file,d/"live-kernel")
            item["live"]={}
            for mode,exe in [("explicit",[file,d/"guest-live"]),("kernel",[d/"live-kernel"])]:
                address = "0x3ea31" if label == "zero-neighbor" else "0x3ea30"
                r=sp.run([*exe,address],capture_output=True,text=True,env=old.ENV,timeout=15)
                item["live"][mode]=[r.returncode,r.stdout.splitlines(),r.stderr.replace(str(d),"TMP")]
        observe("source",d/"rename")
        for label, method, source in [
                ("automatic",DEFAULT,SOURCE),("registered","header",SOURCE),("watch","256560",SOURCE),
                ("zero-neighbor","256561",SOURCE),("renamed",DEFAULT,d/"rename"),("baseline","native",SOURCE),
                ("hidden-auto",DEFAULT,d/"no-anchor"),("hidden-explicit","header",d/"no-anchor"),
                ("strip-auto",DEFAULT,d/"stripped"),("strip-explicit","header",d/"stripped"),
                ("other-code-auto",DEFAULT,d/"other-code"),("other-code-explicit","header",d/"other-code")]:
            f=edit(label,method,source)
            if results[label]["rc"]==0:observe(label,f)
        for k in ("no-anchor","stripped","occupied","other-code"):observe(k,d/k)
        for case in ("alias","adjacent-control","alias-one","adjacent-control-one","equal-owner"):
            for mode in (DEFAULT,"header"):
                edit(case+"-"+mode,mode,d/case,sentinel=True)
        for mode in (DEFAULT,"header"):
            for sentinel in (False,True):
                key=f"no-space-{mode}-{int(sentinel)}";edit(key,mode,d/"occupied",sentinel=sentinel)
        for key,src in [("bash",BASH),("libz",LIBZ),("forward",d/"policy0"),("strict",d/"policy1")]:
            for mode in (DEFAULT,"native"):edit(f"{key}-{mode}",mode,src)
        repeated=edit("repeat",DEFAULT,d/"relocated/automatic","$ORIGIN/plugins")
        if results["repeat"]["rc"]==0:
            observe("repeat",repeated)
            for i in range(3,7):
                step=edit(f"repeat-{i}",DEFAULT,repeated,f"$ORIGIN/{i}")
                if results[f"repeat-{i}"]["rc"]:break
                observe(f"repeat-{i}",step)
                repeated=step
        for label in ("source","automatic","registered","repeat","hidden-auto","strip-auto","other-code-explicit"):
            assert [results[label]["workloads"][k][0] for k in ("version","list","bash","kernel_bash")] == [0,0,43,43],label
        for mode in (DEFAULT,"header"):
            assert results["alias-one-"+mode]["rc"]==1 and "routing" in results["alias-one-"+mode]["error"]
            assert results["adjacent-control-one-"+mode]["rc"]==0 and results["equal-owner-"+mode]["rc"]==0
        for k in ("automatic","registered","renamed","zero-neighbor"):
            assert results[k]["output"] == "b280fccf2514d42d90371d6f07fd6ed7d6d7221437e1b5b687b40b5a0406d241"
        assert results["watch"]["output"]=="b9d09a4bdbd482d0eab96ec91ce1993d89ef9203296c6869a994509e3a4c9b71"
        for mode in (DEFAULT,"header"):
            assert results[f"no-space-{mode}-0"]["output"] is None
            assert results[f"no-space-{mode}-1"]["output"] == hashlib.sha256(b"unmodified sentinel").hexdigest()
        for k in ("libz","bash","forward","strict"):assert results[k+"-main"]["output"] == results[k+"-native"]["output"]
        print(json.dumps({"inputs":source_controls,"guest_sha":sha(d/"guest-live"),"cases":results},indent=1,sort_keys=True))


if __name__=="__main__":
    main()
