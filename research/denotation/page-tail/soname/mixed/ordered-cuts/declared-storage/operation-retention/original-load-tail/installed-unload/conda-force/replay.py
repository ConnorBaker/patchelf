"""Observe Conda libz finalization before and after the same ordinary FORCE request."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
COMMON = runpy.run_path(str(HERE.parent / "replay.py"))
REQUEST = "$ORIGIN/../lib"
INPUT = "c99a8db846910b85d244c5a4188d7a45a3fb93f07cb80c9a4c646a16d7a48bf7"
SELECTED = "9d860196efbcd414150386a64208036e785db3cc9db26f16c30c239bc9de7981"
OUTPUTS = {"selected":"cba6502b980da4ffb76012755adfa3d0d00e827020126932fcf0b983c106542f",
           "upstream":"b1e656e0477faaec300f6e4bd833692a24b960a6ea2686b16750f990dc6ac8b8"}


def run(cmd, **kwargs):
    return subprocess.run(cmd, check=True, capture_output=True, text=True, **kwargs).stdout


def symbol(syms, name):
    values = re.findall(r"^\s*\d+:\s+([0-9a-f]+)\s+\d+\s+\S+\s+\S+\s+\S+\s+\d+\s+"+re.escape(name)+"$",syms,re.M)
    assert len(set(values))==1, name
    return int(values[0],16)


def target(path):
    syms = run(["readelf","-sW",path])
    rel = run(["readelf","-rW",path])
    dyn = run(["readelf","-dW",path])
    ptr = int(re.search(r"\(FINI_ARRAY\)\s+(0x[0-9a-f]+)",dyn)[1],16)
    assert re.search(r"\(FINI_ARRAYSZ\)\s+8 \(bytes\)",dyn)
    fini = symbol(syms,"__do_global_dtors_aux")
    handle = symbol(syms,"__dso_handle")
    guard = symbol(syms,"completed.0")
    for slot, addend in [(ptr,fini),(handle,handle)]:
        assert re.search(rf"^{slot:016x}\s+\S+ R_AARCH64_RELATIVE\s+{addend:x}$",rel,re.M)
    dis = run(["objdump","-d",f"--start-address={fini}",f"--stop-address={fini+72}",path])
    instructions = [(int(m[1],16),m[2],m[3].strip()) for m in
                    re.finditer(r"^\s*([0-9a-f]+):\s+([0-9a-f]{8})\s+(.+)$",dis,re.M)]
    listing = "\n".join(i[2] for i in instructions)
    assert (handle,guard)==(0x30000,0x30008)
    assert re.search(r"adrp\s+x19, 30000.+\nldrb\s+w0, \[x19, #8\]\ntbnz\s+w0, #0, 2ec8",listing)
    assert re.search(r"adrp\s+x0, 2f000.+\nldr\s+x0, \[x0, #3704\]\ncbz\s+x0, 2ebc",listing)
    assert re.search(r"adrp\s+x0, 30000.+\nldr\s+x0, \[x0\]\nbl\s+2dd0 <__cxa_finalize@plt>",listing)
    assert re.search(r"^000000000002fe78\s+\S+ R_AARCH64_GLOB_DAT\s+0+ __cxa_finalize",rel,re.M)
    assert re.search(r"^000000000002fe10\s+\S+ R_AARCH64_JUMP_SLOT\s+0+ __cxa_finalize",rel,re.M)
    [site] = [a for a,_,op in instructions if "<__cxa_finalize@plt>" in op]
    code = b"".join(struct.pack("<I",int(word,16)) for _,word,_ in instructions)
    assert len(code)==72
    image = path.read_bytes()
    physical = COMMON["physical"](image,fini,len(code))
    assert image[physical:physical+len(code)] == code
    return dict(finiArray=ptr,finalizer=fini,handle=handle,guard=guard,versionEntry=symbol(syms,"zlibVersion"),
                call=site,codeSHA=hashlib.sha256(code).hexdigest(),instructions=listing.splitlines())


def unregistered(path, t, tmp):
    script = tmp/"trace.gdb"
    script.write_text(f"""set pagination off
set confirm off
set debuginfod enabled off
set auto-load off
set breakpoint pending on
break zlibVersion
run
set $base = $pc - {t['versionEntry']}
break *($base+{t['finalizer']})
commands
silent
printf "enter-library-finalizer\\n"
continue
end
break *($base+{t['call']})
commands
silent
printf "library-finalize-call (correct handle %d)\\n", $x0 == $base + {t['handle']}
continue
end
continue
""")
    text = run(["gdb","-q","-nh","-nx","-batch","-x",script,"--args",sys.executable,"-c",
                "import ctypes,sys,_ctypes,os; z=ctypes.CDLL(sys.argv[1]); z.zlibVersion(); "
                "_ctypes.dlclose(z._handle); os._exit(0)",path])
    assert "exited normally" in text and "correct handle 0" not in text
    return [text.count("enter-library-finalizer"),text.count("library-finalize-call (correct handle 1)")]


def collect(libz, archives, upstream, tmp):
    assert os.uname().machine=="aarch64" and os.sysconf("SC_PAGE_SIZE")==4096
    sha = COMMON["sha"]
    assert sha(libz)==INPUT and sha(upstream)==COMMON["UPSTREAM"]
    selected = tmp/"patchelf"
    with selected.open("wb") as output:
        subprocess.run(["zstd","-qdc",archives/SELECTED/"patchelf.zst"],stdout=output,check=True)
    assert sha(selected)==SELECTED
    selected.chmod(0o700)
    source = target(libz)
    read = tmp/"read"
    run(["cc","-Wall","-Wextra","-Werror",f"-DLIBZ_HANDLE_VA={source['handle']}",
         f"-DLIBZ_GUARD_VA={source['guard']}",HERE.parent/"unload.c","-ldl","-o",read])
    cases = {"original":libz}
    for label, editor in [("upstream",upstream),("selected",selected)]:
        path = tmp/label
        run([editor,"--force-rpath","--set-rpath",REQUEST,"--output",path,libz])
        assert sha(path)==OUTPUTS[label]
        cases[label] = path
    image = cases["selected"].read_bytes()
    at = COMMON["physical"](image, source["guard"], 8)
    assert image[at:at+8]==b"GCC: (co"
    assert re.search(r"\.comment\s+PROGBITS\s+0+\s+0*"+f"{at:x}"+r"\s",run(["readelf","-SW",cases["selected"]]))
    for name, displacement, bit in [("guard-bit-0",0,1),("guard-bit-1",0,2),("following-byte",1,1)]:
        copy = bytearray(image)
        copy[at+displacement] ^= bit
        path = tmp/name
        path.write_bytes(copy)
        cases[name] = path
    results = {}
    for label, path in cases.items():
        assert target(path)==source
        dyn = run(["readelf","-dW",path])
        rpath = re.findall(r"\(RPATH\).*?\[(.*?)\]",dyn)
        assert rpath==(["$ORIGIN/."] if label=="original" else [REQUEST])
        assert re.findall(r"\(NEEDED\).*?\[(.*?)\]",dyn)==["libc.so.6","ld-linux-aarch64.so.1"]
        ver, crc, guard, callbacks = run([read,path]).split()
        assert ver=="1.3.2" and crc=="cbf43926"
        expect = int(label in {"original","upstream","guard-bit-0"})
        assert int(callbacks)==expect==1-(bytes.fromhex(guard)[0]&1)
        trace = unregistered(path,source,tmp)
        assert trace==[1,expect]
        results[label] = dict(sha=sha(path),rpath=rpath[0],version=ver,crc32=crc,guard=guard,
                              registeredCallbacks=int(callbacks),ordinaryUnregisteredFinalizerEntries=trace[0],
                              ordinaryUnregisteredFinalizeCallsWithLibraryHandle=trace[1])
    assert sha(libz)==INPUT
    return dict(selectedEditor=SELECTED,upstreamEditor=COMMON["UPSTREAM"],source=source,
                selectedGuardFileOffset=at,glibc=run(["getconf","GNU_LIBC_VERSION"]).strip(),cases=results)


if __name__=="__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ["libz","archives","upstream"]:
        parser.add_argument(name,type=lambda p:Path(p).resolve())
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="conda-libz-force-") as d:
        print(json.dumps(collect(args.libz,args.archives,args.upstream,Path(d)),indent=2))
