"""Rebuild the one compound application's Lean import graph and compare with the frozen native."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import runpy
import shutil
import struct
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
J = HERE.parent
BASE = "10298194e63749b5b5d197b87b43b1e38c26295b"
GENERIC = runpy.run_path(str(J/"fresh-selection/replay.py"))
NATIVE = "19d131f2c6fe680714cd17bff5c567dad9bad2585b31f5b1b39769657d2dc276"
MODULES = (["Editor/Header","Editor/StringPool","Editor/Versions","Editor/Section",
            "Projection","Installed","EOFBytes","Editor/Dynamic","Placement","Payload","CheckedGroup",
            "Editor/Interpreter","YieldList","Mapped","LastMapping","Placed","Fresh","Exact",
            "Editor/Stack","Editor/SearchPath","Editor/Output","Digits4096","Main"])
BASE_MODULES = GENERIC["MAIN"]
INTERP = "/lib/ld-linux-aarch64.so.1"
PATH = "/foo:/bar:/xxxxxxxxxxxxxxx"
def digest(data):
    return hashlib.sha256(data).hexdigest()
def materialize(w, apply=True):
    GENERIC["materialize"](w)
    def patch(p):
        subprocess.run(["patch","-s","-p1","-i",p],cwd=w,check=True)
    dy = w/"Editor/Dynamic.lean"
    base = dy.read_bytes()
    (w/"prior").write_bytes(base)
    patch(J/"eof-pool/eof.patch")
    (w/"pool").write_bytes(dy.read_bytes())
    dy.write_bytes(base)
    patch(J/"source-layout/factor.patch")
    dy.write_bytes(subprocess.check_output(["git","merge-file","-p",w/"pool",w/"prior",dy])+(HERE/"Prefix.suffix").read_bytes())
    for p in ("source-layout/Placement","source-layout/Payload","source-layout/CheckedGroup",
              "eof-pool/Installed","eof-pool/EOFBytes","mapped-allocation/LastMapping","mapped-allocation/Mapped",
              "loop-law/YieldList","command-composition/Digits4096"):
        shutil.copyfile(J/(p+".lean"),w/(Path(p).name+".lean"))
    patch(J/"loop-law/direct.patch")
    proj=w/"Projection.lean"
    proj.write_text(proj.read_text().replace("import Editor.Interpreter","import Editor.Header",1))
    main=w/"Main.lean"
    main.write_bytes(b"import Exact\nimport Digits4096\n"+main.read_bytes()+(J/"command-composition/Command.suffix").read_bytes()+(HERE/"Joined.suffix").read_bytes())
    if apply:
        patch(HERE/"join.patch")
    for probe in ("Run.lean","Audit.lean"):
        shutil.copyfile(HERE/probe,w/probe)
def measure(w):
    return {n:{"lines":len((w/(n+".lean")).read_bytes().splitlines()),"sha256":digest((w/(n+".lean")).read_bytes())} for n in MODULES}
def fixtures(w, clang, lld):
    checks = w/"checks"
    checks.mkdir()
    (w/"tail").mkdir()
    original = GENERIC["original"]("tests/no-rpath-prebuild/no-rpath-i386")
    (w/"tail/source").write_bytes(original)
    note = bytearray(original)
    note[327:335] = bytes(8)
    (checks/"note").write_bytes(note)
    alt = bytearray(original)
    index = original.index(b"libc.so.6",0x224,0x224+74)
    assert index == 564
    alt[index] = ord("L")
    (checks/"alt-role").write_bytes(alt)
    asm = ".text\n.globl _start\n_start:\n movl $1,%eax\n movl $73,%ebx\n int $128\n"
    (checks/"before.s").write_text(asm)
    subprocess.run([clang,"--target=i386-linux-gnu","-c","before.s","-o","before.o"],cwd=checks,check=True)
    subprocess.run([lld,"-m","elf_i386","-pie","-dynamic-linker","/lib/a-long-initial-interpreter-name-linux.so.1234","-o","before","before.o"],cwd=checks,check=True)
    raw = bytearray((checks/"before").read_bytes())
    pht = struct.unpack_from("<I",raw,28)[0]
    phnum = struct.unpack_from("<H",raw,44)[0]
    dynamic = [r for i in range(phnum) if (r:=struct.unpack_from("<8I",raw,pht+32*i))[0] == 2]
    (ph,) = dynamic
    start,end = ph[1],ph[1]+ph[4]
    (debug,) = [i for i in range(start,end,8) if struct.unpack_from("<I",raw,i)[0]==21]
    raw[debug:end] = raw[debug+8:end]+bytes(8)
    (checks/"before-spare").write_bytes(raw)
def run(w,sdk,clang,lld,binary):
    materialize(w)
    receipt=json.loads((HERE/"receipt.json").read_text())
    assert measure(w)=={k:{p:v[p] for p in ("lines","sha256")} for k,v in receipt["graph"].items()},"source changed"
    keep={"HOME":str(Path.home()),"PATH":str(sdk)+os.pathsep+os.defpath,
          "LEAN_PATH":str(w),"JOINED_TEST":str(w)}
    def execute(args):
        subprocess.run(args,cwd=w,env=keep,check=True)
    for mod in MODULES:
        paths=subprocess.check_output([sdk/"lean","--deps",mod+".lean"],cwd=w,env=keep,text=True)
        actual=[str(f.relative_to(w))[:-6] for f in map(Path,paths.splitlines()) if f.is_relative_to(w)]
        assert actual==receipt["graph"][mod]["imports"],f"import changed at {mod}"
        execute([sdk/"lean","-j1","-DwarningAsError=true","-o",mod+".olean",mod+".lean"])
    execute([sdk/"leanchecker","--fresh","Main"])
    execute([sdk/"lean","-j1","-DwarningAsError=true","Audit.lean"])
    fixtures(w,clang,lld)
    execute([sdk/"lean","-j1","-DwarningAsError=true","Run.lean"])
    if binary:
        assert digest(binary.read_bytes())==NATIVE
        for src,label in [("tail/source","official"),("checks/note","note"),("checks/before-spare","alternate")]:
            for tail,suffix in [([],"mid"),(["--set-rpath",PATH],"out")]:
                dst=w/"checks"/(label+"-"+suffix)
                execute([binary,"--page-size","4096","--set-interpreter",INTERP,*tail,"--output",dst,w/src])
                assert digest(dst.read_bytes())==receipt["observations"][label][suffix]
        for suffix,derived in [("mid","derived-mid"),("out","derived")]:
            assert (w/"checks"/derived).read_bytes()==(w/"checks"/("official-"+suffix)).read_bytes()
    for file,phoff,old in [("tail/source",52,b"/lib/ld-linux.so.2\0"),
                           ("checks/derived-mid",8192,bytes(19)),("checks/derived",8192,bytes(19))]:
        b=(w/file).read_bytes()
        assert struct.unpack_from("<I",b,28)[0]==phoff and b[308:327]==old
    for n,k in [("derived-mid","mid"),("derived","out")]:
        assert digest((w/"checks"/n).read_bytes())==receipt["observations"]["official"][k]
if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("sdk",type=Path,help="Lean 4.29.1 bin")
    parser.add_argument("clang",type=Path,help="Clang 22.1.8 for the i386 earlier-placement control")
    parser.add_argument("lld",type=Path,help="ld.lld 22.1.8")
    parser.add_argument("--binary",type=Path,help="Optional frozen 10298194e native; compare six fresh file actions")
    a=parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="patchelf-joined-proof-") as root:
        run(Path(root), a.sdk.resolve(), a.clang.resolve(), a.lld.resolve(), a.binary and a.binary.resolve())
