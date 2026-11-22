"""AArch64 GNU-ld source and actual a2d8 normal ADD vs a supplied common index."""
import argparse
import gzip
import hashlib
import json
import os
import runpy
import struct
import subprocess
import sys
import tarfile
import tempfile
from pathlib import Path
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
RESEARCH = HERE.parents[2]
PRODUCT = "a2d8c35487b3163a407f4df9709fab2518af3aed"
NATIVE = "c7a0a5d73ac190f12695a0a6082ff3190e15137585a273f7be56251881c83013"
SDK = Path.home()/".cache/patchelf-research/sdk-recovery-20261120/lean-4.29.1-linux_aarch64/bin"
FIX = runpy.run_path(str(next(RESEARCH.rglob("all-runpaths/independent-readers/fixture.py"))))
SENTINEL = b"sentinel"


def sha(data):
    return hashlib.sha256(data).hexdigest()


def run(args, **kwargs):
    return subprocess.run(list(map(str, args)), text=True, capture_output=True, **kwargs)


def sources(work):
    invoke = subprocess.run
    def compile_client(cmd, **kwargs):
        if "client.c" in cmd:
            (work/"client.c").write_text("extern int answer(void); int value(void){return answer();} unsigned char watch;\n")
            cmd = [*cmd, "-Wl,-soname," + "s"*322]
        return invoke(cmd, **kwargs)
    with patch.object(subprocess, "run", compile_client):
        FIX["generate"](work)
    for initial in ["client.so", "path"]:
        data = bytearray((work/initial).read_bytes())
        secs = FIX["sections"](data)
        dynnum, _, dyn = secs[".dynamic"]
        rows = {t:(o,n) for o in range(dyn[4],dyn[4]+dyn[5],16)
                for t,n in [struct.unpack_from("<QQ",data,o)]}
        cell,old = rows[29]
        cell += 8
        assert (cell,old,rows[14][1]) == (65256,356,33)
        for secname in [".dynstr", ".linked_names"]:
            if secname not in secs:
                continue
            pool = secs[secname][2][4]
            data[pool+34] = 0
            spelling = b"$XRIGIN:x\0" if secname == ".linked_names" else b"$ORIGIN:x\0"
            for idx in [42,100]:
                data[pool+idx:pool+idx+len(spelling)] = spelling
        for secname in [".dynsym", ".symtab"]:
            sym = secs[secname][2]
            namebase = next(h[4] for i,_,h in secs.values() if i == sym[6])
            for off in range(sym[4],sym[4]+sym[5],sym[9]):
                start = namebase + struct.unpack_from("<I",data,off)[0]
                if data[start:data.index(0,start)] == b"watch":
                    assert data[off+4] == 17
                    struct.pack_into("<HQQ",data,off+6,dynnum,dyn[3]+cell-dyn[4],1)
                    break
            else:
                raise AssertionError(secname)
        for entry in [0,0x3d0]:
            for hide in [False,True]:
                b = data.copy()
                struct.pack_into("<Q",b,24,entry)
                if hide:
                    b[secs.get(".linked_names",secs[".dynstr"])[2][4]+42] = ord("!")
                name = f"{initial}-{entry}-{int(hide)}"
                (work/name).write_bytes(b)
                yield initial,entry,hide,work/name


def guest(file):
    script = 'import ctypes as c,sys; h=c.CDLL(sys.argv[1]); print(h.value(),c.c_ubyte.in_dll(h,"watch").value)'
    return run([sys.executable,"-c",script,file],check=True).stdout.strip()


def exercise(native,work,source,dest,cmd):
    original = source.read_bytes()
    dest.write_bytes(SENTINEL)
    p = run(cmd)
    out = dest.read_bytes()
    assert source.read_bytes() == original
    observation = dict(status=p.returncode, stderr=p.stderr.strip(), sha=sha(out), size=len(out))
    if p.returncode:
        assert out == SENTINEL
    else:
        for key,args in [("path",["--print-rpath"]),("needed",["--print-needed"]),("valid",["validate"])]:
            observation[key] = run([native,*args,dest],check=True).stdout.strip()
        observation["guest"] = guest(dest)
    return observation


def offered(lib,sdk,work):
    roots = next(RESEARCH.rglob("restored-public/bindings.json.gz"))
    # Multiple unrelated experiments use this suffix. Select the actual product ledger.
    candidates = [roots, *RESEARCH.rglob("restored-public/bindings.json.gz")]
    records = next(j["graph"] for p in candidates for j in [json.load(gzip.open(p))]
                   if j.get("product") == PRODUCT)
    for name,r in records.items():
        if not name.startswith(("Patchelf.","Cli.")):
            continue
        f = lib.joinpath(*name.split("."))
        assert sha(f.with_suffix(".lean").read_bytes()) == r["source"]
        for ext,digest in r["facets"].items():
            assert sha(f.with_suffix(ext).read_bytes()) == digest
    flags = (lib/"Patchelf/CLI/Flags.lean").read_text()
    code = flags[flags.index("def storedRoleAppend "):flags.index("def flagFile (")]
    call, = (line for line in code.splitlines() if "← storedFromPlan " in line)
    code = code.replace("def storedRoleAppend ","def offeredRoleAppend (i : Nat) ").replace(call,(HERE/"select.txt").read_text().rstrip())
    program = work/"Offer.lean"
    program.write_text("import Patchelf.CLI.Flags\nopen Patchelf Patchelf.CLI Patchelf.Elf ClassView MappedPathSet StoredNeeded\n"+code+(HERE/"main.txt").read_text())
    return program


def replay(work,lib,sdk,native):
    if not native:
        native = work/"patchelf"
        archived = Path.home()/".cache/patchelf-research/verified-native"/NATIVE/"patchelf.zst"
        with native.open("wb") as out:
            subprocess.run(["zstd","-dc",archived],stdout=out,check=True)
        native.chmod(0o700)
    assert sha(native.read_bytes()) == NATIVE
    normal, offers, needed = {}, {}, {}
    env = dict(os.environ, LEAN_PATH=str(lib)) if lib else None
    for kind,entry,hidden,src in sources(work):
        assert not run([native,"validate",src]).returncode and guest(src) == "37 100"
        out = work/(src.name+".out")
        rec = exercise(native,work,src,out,[native,"--add-rpath","x","--output",out,src])
        normal[src.name] = {"source":sha(src.read_bytes()), "source_guest":guest(src), **rec}
        if kind == "path":
            assert (rec["status"] == 0) == hidden
            if hidden:
                expected=bytearray(src.read_bytes());struct.pack_into("<Q",expected,65256,100)
                assert out.read_bytes()==expected and rec["guest"]=="37 100"
        elif entry==0:
            assert rec["status"] == 0 and rec["guest"] == "37 108"
        else:
            assert rec["status"] == 1
        if kind == "path" and entry and not hidden and lib:
            driver=offered(lib,sdk,work)
            for i in [42,100]:
                dest=work/f"offer{i}"
                opts=[sdk/"lean","-DwarningAsError=true","-DmaxHeartbeats=200000","--run",driver,src,i,dest]
                # Pass the private verified tier to Lean only.
                with patch.dict(os.environ, {"LEAN_PATH":env["LEAN_PATH"]}):
                    val=exercise(native,work,src,dest,opts)
                offers[i]=val
                assert val["status"] == (1 if i==42 else 0)
                if i==42:
                    assert val["stderr"]=="initial object data changed"
                else:
                    expected=bytearray(src.read_bytes());struct.pack_into("<Q",expected,65256,i)
                    assert dest.read_bytes()==expected and val["guest"]=="37 100"
    archive=next(RESEARCH.rglob("index-preference/inputs-outputs.tar.gz"))
    with tarfile.open(archive) as ar:
        for name in ["witnessed","witnessed-plain"]:
            data=ar.extractfile(name).read(); src=work/name;src.write_bytes(data); dest=work/(name+".out")
            ret=run([native,"--replace-needed","libbar.so","libfoo.so","--output",dest,src],check=True)
            assert src.read_bytes()==data and not ret.stderr
            needed[name]={"source":sha(data),"output":sha(dest.read_bytes()),"object_cell_8020":struct.unpack_from("<I",dest.read_bytes(),8020)[0]}
        assert (work/"witnessed.out").read_bytes()==ar.extractfile("alt-witnessed").read()
    return {"product":PRODUCT,"native":NATIVE,"ordinary":normal,"offered":offers,"needed":needed}


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--lib",type=Path,help="authenticated flat a2d8 product for the two supplied-index exits")
    ap.add_argument("--sdk",type=Path,default=SDK)
    ap.add_argument("--native",type=Path)
    args=ap.parse_args()
    with tempfile.TemporaryDirectory(prefix="patchelf-reached-index-replay-") as tmp:
        print(json.dumps(replay(Path(tmp),args.lib,args.sdk,args.native),indent=2,sort_keys=True))
