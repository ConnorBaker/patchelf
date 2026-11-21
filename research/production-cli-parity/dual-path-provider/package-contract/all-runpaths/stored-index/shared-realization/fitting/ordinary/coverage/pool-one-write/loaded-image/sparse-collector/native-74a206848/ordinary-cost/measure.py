"""Linux whole-command comparison. Run from the research repository with the two archived editors."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import platform
import shutil
import statistics
import struct
import subprocess
import tempfile
import time

PARENT = "74a206848bb27d4897bb98225b56bb5916509916"
EDITORS = {"old": "9e367fdcdb5183cdd289ae573e88d40444229c2ddd25ae2ae48602869d3f58ab",
           "new": "5a55eeee92ded6f165c7e4ee74a17791fd50ed72b5aa29359b654f2f306a5342"}
ASM = """.data
.globl dense
.type dense, %object
dense: .fill 131072, 1, 0xa5
.size dense, .-dense
"""


def digest(path):
    with path.open("rb") as file:
        return hashlib.file_digest(file, "sha256").hexdigest()


def prepare(stage, conda):
    sources = {}
    for name, expected in {
        "libz.so.1.3.2": "c99a8db846910b85d244c5a4188d7a45a3fb93f07cb80c9a4c646a16d7a48bf7",
        "libzstd.so.1.5.7": "e7808cb1d5adf241cb251ac0cb0f3b4497f404880aca38338126d740e64d567f",
    }.items():
        sources[name] = stage/name
        shutil.copyfile(conda/name, sources[name])
        assert digest(sources[name]) == expected
    asm = stage/"dense.s"
    asm.write_text(ASM)
    subprocess.run(["as", "-o", "dense.o", asm], cwd=stage, check=True)
    dense = stage/"dense.so"
    subprocess.run(["ld", "-shared", "--build-id=none", "--disable-new-dtags", "-rpath",
                    "$ORIGIN/.", "-o", dense, "dense.o"], cwd=stage, check=True)
    assert bytes([0xa5])*131072 in dense.read_bytes()
    sources["dense"] = dense
    blob = subprocess.check_output(["git", "show", PARENT+":lean/tests/fixtures/split-bss.so.gz"])
    data = bytearray(gzip.decompress(blob))
    base, = struct.unpack_from("<Q", data, 32)
    stride, count = struct.unpack_from("<HH", data, 54)
    slot, = [p for p in range(base, base+stride*count, stride)
             if struct.unpack_from("<I", data, p)[0] == 1 and struct.unpack_from("<QQ", data, p+32) == (0, 1<<20)]
    for name, prefix in (("split", 0), ("mixed", 4)):
        struct.pack_into("<Q", data, slot+32, prefix)
        sources[name] = stage/(name+".so")
        sources[name].write_bytes(data)
    return sources


def measure(stage, editors, label, src):
    sha = digest(src)
    request = "$ORIGIN/lib" if label in ("split", "mixed") else "$ORIGIN"
    samples = []
    hashes = {}
    dest = stage/"out.so"
    # One warmup per editor, then four balanced ABBA blocks (eight samples each).
    for n, who in enumerate(["old","new"] + ["old","new","new","old"]*4):
        dest.unlink(missing_ok=True)
        with tempfile.TemporaryFile() as stdout, tempfile.TemporaryFile() as stderr:
            t0 = time.perf_counter_ns()
            proc = subprocess.Popen([editors[who], "--force-rpath", "--set-rpath", request,
                                     "--output", dest, src], stdout=stdout, stderr=stderr)
            _, status, usage = os.wait4(proc.pid, 0)
            elapsed = time.perf_counter_ns() - t0
            proc.returncode = os.waitstatus_to_exitcode(status)
            stdout.seek(0)
            stderr.seek(0)
            out, err = stdout.read().decode(), stderr.read().decode()
        assert proc.returncode == int((who,label)==("old","mixed")), (label,who,err)
        if proc.returncode == 0:
            result = digest(dest)
            assert not out and not err
            assert subprocess.check_output([editors[who],"--print-rpath",dest]).rstrip(b"\n") == request.encode()
            hashes.setdefault(who,result)
            assert hashes[who] == result
        else:
            result = None
            assert not dest.exists() and err and not out
        samples.append(dict(editor=who,warmup=n<2,exit=proc.returncode,output=result,stdout=out,stderr=err,
                            ns=elapsed,user=usage.ru_utime,system=usage.ru_stime,rssKiB=usage.ru_maxrss))
    assert digest(src)==sha and len(set(hashes.values()))==1
    return dict(input=sha,size=src.stat().st_size,request=request,samples=samples)


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    for name in ("old","new","conda","output"):
        ap.add_argument(name,type=Path)
    args=ap.parse_args()
    editors={"old":args.old.resolve(),"new":args.new.resolve()}
    assert {w:digest(p) for w,p in editors.items()} == EDITORS
    with tempfile.TemporaryDirectory() as t:
        stage=Path(t)
        sources=prepare(stage,args.conda)
        cases={k:measure(stage,editors,k,p) for k,p in sources.items()}
    data=dict(editors=EDITORS,host=platform.uname()._asdict(),assembler=subprocess.check_output(["as","--version"],text=True).splitlines()[0],
              linker=subprocess.check_output(["ld","--version"],text=True).splitlines()[0],cases=cases)
    args.output.write_text(json.dumps(data,indent=2)+"\n")
    for k,case in cases.items():
        for who in editors:
            a=[r for r in case["samples"] if r["editor"]==who and not r["warmup"]]
            print(k,who,a[0]["exit"],round(statistics.median(r["ns"] for r in a)/1e6,2),
                  int(statistics.median(r["rssKiB"] for r in a)),a[0]["output"])


if __name__=="__main__":
    main()
