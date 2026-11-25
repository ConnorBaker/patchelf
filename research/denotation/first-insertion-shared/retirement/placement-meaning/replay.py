"""Compare the fixed and freely located requests on linked, executable ELF packages."""
import hashlib
import io
import json
import os
from pathlib import Path
import runpy
import shutil
import struct
import subprocess
import sys
import tarfile
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
BASE = "84afd16543d37709cacffd22b4c649c59af77f24"
NATIVE = "b929868c47d86d20dd1f38e62c26192eb387b12c944dfdf5c2015c8a5f816fe2"
suite = runpy.run_path(str(HERE.parent/"version-meaning/publication/distribution/replay.py"))
fixture = suite["SOURCE"]["h"]
run = fixture["run"]
call = suite["call"]
sha = suite["sha"]


def segments(data):
    head = struct.unpack_from("<Q",data,32)[0]
    size,n = struct.unpack_from("<HH",data,54)
    assert size == 56
    return [struct.unpack_from("<II6Q",data,head+i*size) for i in range(n)]


def matrix(work, editor):
    exe = editor/".lake/build/bin/patchelf"
    src, out = (work/x for x in ("vexe-lld","official"))
    req = (work/"path").read_text()
    run(exe,"--set-rpath",req,"--output",out,src)
    result = run("lake","env","lean",HERE/"Placement.lean",cwd=editor/"proofs",
                 env=suite["ENV"]|{"PLACEMENT_PACKAGE":str(work)})
    rows = [line.split("\t") for line in result.stdout.decode().splitlines()]
    assert len(rows) == 144
    for role in ("cell","array","entire-load"):
        role_rows = [r for r in rows if r[0] == role]
        assert any(r[7]=="ok" for r in role_rows)
        assert all(r[7]=="error" or int(r[9]) != int(r[2]) for r in role_rows)
    (work/"independent-array").chmod(0o755)
    return rows


def run_guest(app, *args, extra=None):
    proc = subprocess.run([app,*args],env={"PATH":os.defpath, "LC_ALL":"C"}|(extra or {}),capture_output=True)
    return [proc.returncode,proc.stdout.decode().strip(),proc.stderr.decode().strip()]


def captures(work, editor):
    fixture["sources"](work)
    request = fixture["REQUEST"]
    (work/"path").write_text(request)
    named = work/"named"
    sub = Path("scratch/verdef-relocate")
    (named/sub).mkdir(parents=True)
    shutil.copyfile(HERE/"named.c",named/sub/"vexe.c")
    shutil.copyfile(work/sub/"vexe.map",named/sub/"vexe.map")
    run("cc","-Wall","-Wextra","-Werror","-O0","-no-pie","-fno-pie","-fuse-ld=lld","-rdynamic",
        "-Wl,--version-script="+str(sub/"vexe.map"),"-o",sub/"vexe-lld",sub/"vexe.c",cwd=named)
    shutil.copy2(named/sub/"vexe-lld",named/"vexe-lld")
    (named/"path").write_text(request)
    result = {}
    for case,directory in (("official",work),("named",named)):
        rows = matrix(directory,editor)
        result[case] = {"placements":rows,"files":{n:sha(directory/n) for n in ("vexe-lld","official","independent-array")}}
    files = ("vexe-lld","official","independent-array")
    named_out = {n:run_guest(named/n) for n in files}
    named_out["skipping_cell"] = run_guest(named/"independent-array","--skip-cell-check")
    assert [v[0] for v in named_out.values()] == [0,0,71,0]
    assert named_out["vexe-lld"][1] == named_out["official"][1] == "result=42 same_cell=1 same_target=1 same_root=1"
    assert named_out["independent-array"][1] == named_out["skipping_cell"][1] == "result=42 same_cell=0 same_target=1 same_root=1"
    result["named"]["processes"] = named_out
    data = (work/"vexe-lld").read_bytes()
    pd, = [p for p in segments(data) if p[0]==2]
    backing, = [p for p in segments(data) if p[0]==1 and p[2]<=pd[2]<p[2]+p[5]]
    source_rows = list(struct.iter_unpack("<QQ",data[pd[2]:pd[2]+pd[5]]))
    arr, = [value for key,value in source_rows if key==26]
    fini, = [value for key,value in source_rows if key==13]
    rx, = [p for p in segments(data) if p[0]==1 and p[1]==5 and p[2]<=backing[2]-8<p[2]+p[5]]
    main = work/"file-backed-bss"
    before = bytearray(data)
    i = segments(data).index(backing)
    head = struct.unpack_from("<Q",data,32)[0]
    struct.pack_into("<Q",before,head+i*56+32,backing[6])
    main.write_bytes(before)
    main.chmod(0o755)
    run("cc","-O2","-Wall","-Wextra","-Werror","-shared","-fPIC",HERE/"observe.c","-o",work/"observe.so")
    env = {"LD_PRELOAD":str(work/"observe.so"),"DYNAMIC_ROOT":str(pd[3]),"ARRAY_CELL":str(arr),
           "BSS_START":str(backing[3]+backing[5]),"BSS_SIZE":str(backing[6]-backing[5])}
    observations = {name:run_guest(work/name,extra=env) for name in (*files,"file-backed-bss")}
    for code,stdout,_ in observations.values(): assert code==0 and stdout=="42"
    fields = {name:[int(n) for n in x[2].split()] for name,x in observations.items()}
    assert all(f[2]==f[3] and f[5:8]==[1,1,1] for f in fields.values())
    assert [fields[n][4] for n in files] == [1,1,0]
    assert [fields[n][-1] for n in files] == [0,0,0] and fields["file-backed-bss"][-1]>0
    at = backing[2]-8
    assert data[at:at+8] != fini.to_bytes(8,"little")
    result["official"] |= {"processes":observations,"zero_tail":[backing[3]+backing[5],backing[6]-backing[5]],
        "fixed_cell_va":arr,"root_va":pd[3],"in_place_prefix":{"file":at,"rx_va":rx[3]+at-rx[2],
          "original":data[at:at+8].hex(),"required":fini.to_bytes(8,"little").hex()},
        "file_backed_bss_sha256":sha(main)}
    return result


def interp(work, binary):
    app = work/"reverse"
    outcomes = {}
    for n in (200,1200):
        path = "/lib"+"/."*n+"/ld-linux-aarch64.so.1"
        out = work/("reverse-out-"+str(n))
        out.unlink(missing_ok=True)
        cmd = subprocess.run([binary,"--set-interpreter",path,"--output",out,app],capture_output=True)
        record = dict(code=cmd.returncode,path_bytes=len(path),stderr=cmd.stderr.decode().strip())
        if cmd.returncode == 0:
            b = out.read_bytes()
            ph = struct.unpack_from("<Q",b,32)[0]
            pd, = [p for p in segments(b) if p[0]==3]
            assert b[pd[2]:pd[2]+pd[5]] == path.encode()+b"\0"
            assert run_guest(out) == [0,"package",""]
            record |= dict(file=sha(out),phoff=ph,loads=sum(p[0]==1 for p in segments(b)),interpreter_va=pd[3])
        else: assert not out.exists()
        outcomes[str(n)] = record
    return outcomes


def ablate(work, editor):
    exe=editor/".lake/build/bin/patchelf"
    (work/"reverse.c").write_text('#include <stdio.h>\nint main(void) { return puts("package") < 0; }\n')
    run("cc","-O2","-fPIE","-pie","-fuse-ld=bfd","reverse.c","-o","reverse",cwd=work)
    out = {}
    fresh,main = editor/"Editor/Dynamic.lean",editor/"Main.lean"
    original = {p:p.read_text() for p in (fresh,main)}
    for mode in ("preview","no_fresh","no_callback"):
        if mode == "no_fresh":
            s=original[fresh]; first=s.index("  let f :=",s.index("def freshPlace ")); last=s.index("private def Image.placementReads",first)
            fresh.write_text(s[:first]+'  throw "no fresh placement"\n\n'+s[last:])
        elif mode == "no_callback":
            fresh.write_text(original[fresh])
            line="return ← FirstRunpath.realize input path tag c.pageSize <|> .error reason"
            assert original[main].count(line) == 1
            main.write_text(original[main].replace(line,"return ← .error reason"))
        if mode != "preview": call("lake","build","patchelf",cwd=editor)
        if mode == "preview": assert sha(exe)==NATIVE
        result = {}
        for f in ("vexe-lld","named/vexe-lld"):
            target=work/"first-out";target.unlink(missing_ok=True)
            cmd=subprocess.run([exe,"--set-rpath",fixture["REQUEST"],"--output",target,work/f],capture_output=True)
            if mode=="no_callback":
                assert cmd.returncode==1 and not target.exists()
            else:
                assert cmd.returncode==0 and sha(target)==sha((work/f).with_name("official"))
            result[f] = [cmd.returncode,sha(target) if target.exists() else None,cmd.stderr.decode().strip()]
        out[mode] = {"native":sha(exe),"first_path":result,"interpreter":interp(work,exe)}
    for p,s in original.items():p.write_text(s)
    assert out["preview"]["interpreter"]==out["no_callback"]["interpreter"]
    assert out["preview"]["interpreter"]["200"]==out["no_fresh"]["interpreter"]["200"]
    assert out["preview"]["interpreter"]["1200"]["loads"]==3 and out["no_fresh"]["interpreter"]["1200"]["code"]==1
    return {**out,"interpreter_original":sha(work/"reverse")}


def build(work):
    archive = subprocess.check_output(["git","archive",BASE,"editor"],cwd=ROOT)
    with tarfile.open(fileobj=io.BytesIO(archive)) as t:t.extractall(work,filter="data")
    e=work/"editor"
    local=ROOT/"editor/proofs/.lake/packages/batteries"
    if local.exists():
        d=e/"proofs/.lake/packages/batteries";d.parent.mkdir(parents=True)
        call("git","clone","--quiet","--no-checkout","--local",local,d,cwd=work)
        call("git","checkout","--quiet","4af7237d146261353907b06a01b6f3fc06cfa067",cwd=d)
        call("git","remote","set-url","origin","https://github.com/leanprover-community/batteries",cwd=d)
    call("lake","build","patchelf",cwd=e)
    call("sh","proofs/check",cwd=e)
    return e


def evidence(work,editor):
    assert sha(editor/".lake/build/bin/patchelf")==NATIVE
    parts=suite["cost"](editor)
    cost={k:[sum(v[i] for v in group.values()) for i in (0,1)] for k,group in parts.items()}
    return dict(base=BASE,native=NATIVE,cost=cost,packages=captures(work,editor),ablation=ablate(work,editor))


if __name__=="__main__":
    with TemporaryDirectory(prefix="patchelf-placement-meaning-") as temp:
        w=Path(temp)
        print(json.dumps(evidence(w,build(w)),indent=2,sort_keys=True))
