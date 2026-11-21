"""Compare the full live mixed object across ordinary upstream SET and a one-byte control."""
import argparse
import ctypes
import hashlib
import json
import os
import re
import struct
import subprocess as sp
import sys
import tarfile
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
N = 1 << 21
SITES = (0, N//2-1, N//2, N//2+1, N//2+2, N//2+3, N-1)
REQUEST = "$ORIGIN/lib"


def dump_live(file):
    dso = ctypes.CDLL(str(file), mode=os.RTLD_NOW | os.RTLD_LOCAL)
    getter = dso.package_get
    getter.argtypes = [ctypes.c_size_t]
    getter.restype = ctypes.c_uint
    value = (ctypes.c_ubyte*N).in_dll(dso, "package_zero")
    sys.stdout.buffer.write(bytes(getter(i) for i in SITES) + bytes(value))


def sha(data):
    return hashlib.sha256(data).hexdigest()


def compare(work, ref, selected):
    known = json.loads((HERE / "matched.json").read_text())
    assert sha(ref.read_bytes()) == known["upstream"]
    if selected.suffix == ".zst":
        native = work / "selected"
        with native.open("wb") as f:
            sp.run(["zstd", "-dc", selected], stdout=f, check=True)
        native.chmod(0o700)
    else:
        native = selected
    assert sha(native.read_bytes()) == known["native"]
    source, out, control = [work/(n+".so") for n in ("original","upstream","changed")]
    with tarfile.open(HERE/"fixture-inputs.tar.gz","r:gz") as tar:
        source.write_bytes(tar.extractfile("file-prefix.so").read())
    assert sha(source.read_bytes()) == known["cases"]["file-prefix"]["sha"]
    env = {"PATH":os.defpath, "LC_ALL":"C"}
    refused = work/"sentinel"
    refused.write_bytes(b"old destination")
    def edit(tool, dest):
        return sp.run([tool,"--force-rpath","--set-rpath",REQUEST,"--output",dest,source],
                      env=env,capture_output=True,text=True,timeout=30)
    selected_run = edit(native,refused)
    assert selected_run.returncode == 1 and selected_run.stderr.strip() == "patchelf: unsupported i386 runtime extent"
    assert refused.read_bytes() == b"old destination"
    upstream = edit(ref,out)
    assert upstream.returncode == 0 and sha(out.read_bytes())==known["cases"]["file-prefix-upstream"]["sha"]
    # Preserve path edit, symbols and remaining header fields, zero the last
    # byte previously sourced from the four-byte ELF magic at the midpoint.
    data = bytearray(out.read_bytes())
    start, = struct.unpack_from("<Q",data,32)
    step, count = struct.unpack_from("<HH",data,54)
    slots = range(start,start+step*count,step)
    slot, = [off for off in slots if struct.unpack_from("<II6Q",data,off)
             == (1,6,0,0x120000,0x120000,4,N//2,65536)]
    struct.pack_into("<Q",data,slot+32,3)
    control.write_bytes(data)
    assert [i for i,(x,y) in enumerate(zip(out.read_bytes(),data,strict=True)) if x!=y] == [slot+32]
    memory = {}
    receipt = {}
    for label,path in [("original",source),("upstream",out),("changed_control",control)]:
        sp.run([native,"validate",path],env=env,check=True,capture_output=True)
        dynamic = sp.check_output(["readelf","-Wd",path],env=env,text=True)
        paths = re.findall(r"\((RPATH|RUNPATH)\).*?\[(.*?)\]",dynamic)
        assert paths == ([("RUNPATH","$ORIGIN/initial-private-lib")] if label=="original" else [("RPATH",REQUEST)])
        dump = sp.check_output(["/usr/bin/python3","-I","-S",__file__,"--dump",path],env=env,cwd="/",timeout=30)
        getters, whole = dump[:len(SITES)], dump[len(SITES):]
        assert len(whole)==N and all(whole[i]==g for i,g in zip(SITES,getters,strict=True))
        memory[label]=whole
        receipt[label]={"file_sha":sha(path.read_bytes()),"array_sha":sha(whole),"length":N,"getters":list(getters),
                        "path":paths[0],"validate":0,"midpoint_bytes":whole[N//2:N//2+4].hex()}
    unchanged=memory["original"]==memory["upstream"]
    assert unchanged and memory["original"][N//2:N//2+4]==b"\x7fELF"
    delta=[(i,x,y) for i,(x,y) in enumerate(zip(memory["original"],memory["changed_control"],strict=True)) if x!=y]
    assert delta==[(N//2+3,70,0)]
    assert sha(source.read_bytes())==known["cases"]["file-prefix"]["sha"]
    return {"selected_native":known["native"],"upstream_native":known["upstream"],"request":REQUEST,
            "selected_exit":1,"selected_stderr":selected_run.stderr.strip(),"selected_sentinel_preserved":True,"upstream_exit":0,
            "original_upstream_whole_object_equal":unchanged,"control_changes_to_original":delta,
            "changed_control_header_byte":slot+32,"getter_indices":SITES,"images":receipt}


if __name__ == "__main__":
    if len(sys.argv)==3 and sys.argv[1]=="--dump":
        dump_live(Path(sys.argv[2]))
    else:
        p=argparse.ArgumentParser(description=__doc__)
        p.add_argument("--upstream",required=True,type=Path)
        p.add_argument("--native",required=True,type=Path)
        p.add_argument("--report",type=Path)
        a=p.parse_args()
        with tempfile.TemporaryDirectory(prefix="mixed-object-retention-") as temp:
            result=compare(Path(temp),a.upstream.resolve(),a.native.resolve())
        if a.report:
            a.report.write_text(json.dumps(result,indent=2)+"\n")
        print("PASS 2,097,152 bytes retained; matched change differs once at midpoint + 3")
