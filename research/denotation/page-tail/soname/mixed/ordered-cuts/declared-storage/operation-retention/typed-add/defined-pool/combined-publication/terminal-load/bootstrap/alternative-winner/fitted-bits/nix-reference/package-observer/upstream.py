"""Compare upstream path handling on the two real overlapping-hash DSOs."""
import ctypes
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from overlap import ASSEMBLY, KEY, TARGET, WANTED, registration, sections

REV = "2b4b49d36b62690860414dd127f567be4f1f3208"
HERE = Path(__file__).resolve().parent
SYMBOL = (KEY[1:] + b"-lib/path").decode()


def observe(path):
    class LinkMap(ctypes.Structure):
        _fields_ = [("bias", ctypes.c_ulong), ("name", ctypes.c_char_p),
                    ("ld", ctypes.POINTER(ctypes.c_ulong))]
    dso = ctypes.CDLL(str(path))
    link = ctypes.POINTER(LinkMap)()
    assert ctypes.CDLL(None).dlinfo(ctypes.c_void_p(dso._handle), 2, ctypes.byref(link)) == 0
    m = link.contents
    dynamic = {}
    for n in range(64):
        tag, value = m.ld[2*n], m.ld[2*n+1]
        if not tag:
            break
        dynamic[tag] = value
    return {"window": ctypes.string_at(m.bias+451, 63).hex(), "call": getattr(dso, SYMBOL)(),
            "paths": [[tag, ctypes.string_at(dynamic[5]+dynamic[tag]).decode()] for tag in (15, 29) if tag in dynamic]}


def experiment(work):
    for name in ["patchelf.cc", "patchelf.h", "elf.h"]:
        (work/name).write_bytes(subprocess.check_output(["git", "-C", HERE, "show", f"{REV}:src/{name}"]))
    tool = work/"patchelf"
    subprocess.run(["c++", "-std=c++17", "-O1", "patchelf.cc", "-o", tool], cwd=work, check=True)
    asm = work/"source.s"
    asm.write_text(ASSEMBLY.read_text().replace("EXPORT_NAME", '"'+SYMBOL+'"'))
    subprocess.run(["as", asm, "-o", work/"input.o"], check=True)
    rows = {}
    for layout in ("overlap", "separated"):
        prefix = KEY[:31] if layout == "overlap" else b"Z"+KEY[1:31]
        old = (b"/test/"+prefix+KEY+b"-lib/path").decode()
        src = work/(layout+".so")
        subprocess.run(["ld", "-s", "-shared", "--hash-style=gnu", "-soname", WANTED, "-rpath", old,
                        work/"input.o", "-o", src], check=True)
        before = src.read_bytes()
        assert before.index(KEY) == 482 and before.count(KEY) == 1
        pool = sections(before)[b".dynstr"]
        assert pool[3] == pool[4]
        original = observe(src)
        assert original["call"] == 42 and original["window"] == (prefix+KEY).hex()
        for op, arguments in [("set", ["--set-rpath", WANTED]),
                              ("force", ["--force-rpath", "--set-rpath", WANTED]),
                              ("remove", ["--remove-rpath"])]:
            dst = work/(layout+"-"+op+".so")
            proc = subprocess.run([tool, "--debug", *arguments, "--output", dst, src], text=True,
                                  capture_output=True, check=True)
            assert src.read_bytes() == before
            observed = json.loads(subprocess.check_output([sys.executable, "-B", __file__, "observe", dst]))
            assert observed["call"] == 42
            expected = [] if op == "remove" else [[15 if op == "force" else 29, WANTED]]
            assert observed["paths"] == expected
            store, refs = registration(dst)
            data = dst.read_bytes()
            assert TARGET in refs and data.count(KEY) == 1
            rows[layout+"-"+op] = dict(original=sha256(before).hexdigest(), output=sha256(data).hexdigest(),
                size=len(data), hashOffset=data.index(KEY), registered=store, references=refs, native=observed,
                keepsOriginalWindow=(observed["window"] == original["window"]),
                sharedTwo=("Number of rpath references: 2" in proc.stderr))
    return rows


if __name__ == "__main__":
    if len(sys.argv) == 3 and sys.argv[1] == "observe":
        print(json.dumps(observe(Path(sys.argv[2]))))
    else:
        with TemporaryDirectory(prefix="patchelf-upstream-window-") as scratch:
            print(json.dumps(experiment(Path(scratch)), indent=2, sort_keys=True))
