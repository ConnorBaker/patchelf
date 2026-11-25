"""A rejected representation for the original 26-cell LLD executable."""
import hashlib
import json
import resource
import runpy
import signal
import subprocess
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[4]
OLD = ROOT / "research/compact-editor/active-table-source"
fixture = runpy.run_path(str(OLD / "lld-first/readers/replay.py"))
geometry = runpy.run_path(str(OLD / "lld-startup/geometry.py"))
PH, SH, DYN = (geometry[key] for key in ("PH", "SH", "DYN"))
env = fixture["FIXED"]
native = ROOT / "editor/.lake/build/bin/patchelf"

def digest(b):
    return hashlib.sha256(b).hexdigest()

def witness(src, path):
    ph, sh, ps, ss, _, dyn, _, _, _, _, words = geometry["structure"](src)
    tags = dict(words)
    row, first = next((i, p) for i, p in ps if p[0] == 1)
    sec, pool = next((i, s) for i, s in ss if s[1] == 3 and s[3] == tags[5])
    assert first[1] == 4 and first[2] == 0 and first[5] == first[6]
    assert tags[10] == pool[5] < len(path)+1 and 21 in tags
    file_offset = len(src)
    out = bytearray(src + src[pool[4]:pool[4]+pool[5]] + path + b"\0")
    addr = first[3] + file_offset
    for size in geometry["PAGES"]:
        assert first[3] + (len(out)+size-1)//size*size <= min(
            p[3]//size*size for i, p in ps if p[0] == 1 and i != row)
    first[5] = first[6] = len(out)
    PH.pack_into(out, ph+PH.size*row, *first)
    pool[3:6] = [addr, file_offset, len(out)-file_offset]
    SH.pack_into(out, sh+SH.size*sec, *pool)
    for i, (tag, value) in enumerate(words):
        pair = {5: (5, addr), 10: (10, pool[5]), 21: (29, tags[10])}.get(tag, (tag, value))
        DYN.pack_into(out, dyn[2]+i*DYN.size, *pair)
    debug_addr = dyn[3] + next(i for i,w in enumerate(words) if w[0] == 21)*DYN.size + 8
    return out, {"original_debug_slot":hex(debug_addr), "original_init_slot":hex(tags[25]),
                 "rows":len(words), "load_address":hex(first[3]), "load_bytes":len(out)}

def check():
    # The old debugger reader aborts on loss of its active DT_DEBUG slot.
    resource.setrlimit(resource.RLIMIT_CORE, (0,0))
    path = fixture["REQUEST"].encode()
    with tempfile.TemporaryDirectory(prefix="patchelf-first-capacity-") as tmp:
        work = Path(tmp)
        fixture["sources"](work)
        original = work / "vexe-lld"
        src = original.read_bytes()
        assert digest(src) == "a066a8b40f18081ac36273a673ec4ea623b3543f66ede30bc782af98215e71ed"
        out, facts = witness(src, path)
        edited = work / "edited"
        edited.write_bytes(out)
        edited.chmod(0o755)
        subprocess.run(["cc","-shared","-fPIC",OLD/"version-package/version-reader.c","-ldl",
                        "-o",work/"version.so"], env=env, check=True)
        for exe, spelling in [(original,b""),(edited,path)]:
            assert subprocess.check_output([native,"--print-rpath",exe],env=env) == spelling+b"\n"
            observed = subprocess.run([exe],env=env | {"LD_PRELOAD":str(work/"version.so")},
                                       check=True,capture_output=True)
            assert (observed.stdout,observed.stderr) == (b"42", b"exported_api@MYAPP_1.0=42\n")
            observed = subprocess.run([exe],env=env | {"LD_PRELOAD":str(work/"live.so"),
                    "ORIGINAL_DEBUG_SLOT":facts["original_debug_slot"],
                    "ORIGINAL_INIT_SLOT":facts["original_init_slot"]},capture_output=True)
            if exe == original:
                assert observed.returncode == 0 and b"same_debug=1" in observed.stderr and b"live=1" in observed.stderr
            else:
                assert observed.returncode == -signal.SIGABRT
        assert digest(out) == "c83e605bbd0add934e801b7ed24fccc8f0adc547068b732fef26f45298e01e91"
        print(json.dumps(facts | {"source":digest(src), "emitted":digest(out),"versioned_call":42,
              "original_debug_slot_live":True,"edited_debug_reader_signal":"SIGABRT"},sort_keys=True))

if __name__ == "__main__":
    check()
