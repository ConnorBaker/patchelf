"""Check the byte-path C ABI and the original eight cache/search-path scripts on a built checkout."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

p = argparse.ArgumentParser(description=__doc__)
for option in ("product", "lean-include", "upstream", "upstream-build", "output"):
    p.add_argument("--" + option, required=True, type=Path)
args = p.parse_args()
product, incl, source, build, output = (x.resolve() for x in vars(args).values())
project = product / "lean"
pin = "63b0c610b120dfc42b7b5524b3fd185b94b7081c"
assert not subprocess.check_output(["git", "-C", product, "diff", pin, "--", "lean"])
exe = project / ".lake/build/bin/patchelf"
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
output.mkdir(parents=True, exist_ok=False)
testnames = sorted(f.stem for f in (source/"tests").glob("build-resolution-cache*.sh"))
testnames += ["shrink-rpath", "shrink-rpath-with-allowed-prefixes"]
assert len(testnames) == 8
cases = {}
with tempfile.TemporaryDirectory(prefix="cache-review-",dir=output) as work:
    work = Path(work)
    tests, bin = work/"tests", work/"src"
    tests.mkdir(); bin.mkdir()
    (bin/"patchelf").symlink_to(exe)
    for name in ("main","main-no-pie","main-emit-relocs","libfoo.so","libbar.so","pad-to-page"):
        shutil.copy2(build/"tests"/name,tests/name)
    for name in testnames:
        script = source/"tests"/(name+".sh")
        log = output/(name+".log")
        with log.open("wb") as stream:
            proc = subprocess.run(["bash","-e",script], cwd=tests, stdout=stream, stderr=subprocess.STDOUT)
        assert proc.returncode == 0, (name, proc.returncode, str(log))
        cases[name] = {"script_sha256":sha(script),"exit":proc.returncode}
    generated = project/".lake/build/ir/Patchelf/Elf/ResolutionCacheIO.c"
    symbol = "patchelf_posix_access_bytes"
    decl, = re.findall(r"^lean_object\* "+symbol+r"\([^;]+\);$", generated.read_text(), re.M)
    assert "uint32_t, uint8_t" in decl
    for label, sig, expected in [("generated",decl,True),("extra_io_world",decl[:-2]+", lean_object*);",False)]:
        header = work/(label+".h")
        header.write_text("#include <lean/lean.h>\n"+sig+"\n")
        probe = subprocess.run(["cc","-fsyntax-only","-Werror","-D_POSIX_C_SOURCE=200809L",
            "-I"+str(incl),"-include",header,project/"ffi/posix.c"],capture_output=True)
        assert (probe.returncode==0) == expected
        if not expected:
            assert symbol.encode() in probe.stderr and b"conflicting types" in probe.stderr
report = {"source":pin,"exe_sha256":sha(exe),"host_tests":cases,
          "generated_declaration":decl,"abi":{"actual":"pass","extra_io_world":"rejected"}}
(output/"receipt.json").write_text(json.dumps(report,indent=2)+"\n")
