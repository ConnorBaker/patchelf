"""Run bare BUILD with empty, unset and full-stderr diagnostic environments on private ELF files."""
import ctypes
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

tool = Path(sys.argv[1]).resolve()
assert hashlib.sha256(tool.read_bytes()).hexdigest() == "b75db648d92d36defec6c990f74a05c3441ebaad5a3bb00725ed4ab41120e03a"
with tempfile.TemporaryDirectory(prefix="patchelf-warning-source-") as temporary:
    work = Path(temporary)
    exe, lib = work/"true", work/"empty.so"
    shutil.copyfile("/usr/bin/true", exe)
    exe.chmod(0o755)
    subprocess.run(["cc","-shared","-fPIC","-nostdlib","-Wl,--enable-new-dtags,-rpath,/not-needed","-x","c","-","-o",lib],
                   input=b"int package_value(void) { return 37; }\n",check=True)
    for src, shape in [(exe, "NEEDED and no path"), (lib, "nonempty path and no NEEDED")]:
        path = subprocess.check_output([tool,"--print-rpath",src])
        needed = subprocess.check_output([tool,"--print-needed",src])
        assert (path == b"\n" and bool(needed)) if src == exe else (path == b"/not-needed\n" and not needed)
        data = src.read_bytes()
        os.utime(src,ns=(1000000000,1000000000))
        for debug in [False, True]:
            env = dict(os.environ)
            env.pop("PATCHELF_DEBUG",None)
            if debug: env["PATCHELF_DEBUG"] = ""
            for full in [False, True]:
                with open("/dev/full","wb",buffering=0) as sink:
                    output = subprocess.run([tool,"--build-resolution-cache",src],stdout=subprocess.PIPE,
                                            stderr=sink if full else subprocess.PIPE,env=env)
                assert (output.returncode,output.stdout) == (0,b"")
                if not full:
                    start = f"patching ELF file '{src}'\n".encode() if debug else b""
                    assert output.stderr == start+b"warning: --build-resolution-cache: no DT_NEEDED entries or run path to resolve; no cache written\n"
                assert src.read_bytes() == data and src.stat().st_mtime_ns == 1000000000
                print(shape, "debug", debug, "full", full, "exit 0, original bytes and mtime")
    subprocess.run([exe],check=True)
    assert ctypes.CDLL(str(lib)).package_value() == 37
    print("original executable and shared function run after all eight BUILD commands")
    directory, miss = work/"empty", work/"missing-providers"
    directory.mkdir()
    subprocess.run([tool,"--set-rpath",directory,"--output",miss,exe],check=True)
    env = dict(os.environ)
    env.pop("PATCHELF_DEBUG",None)
    src_bytes = miss.read_bytes()
    os.utime(miss,ns=(1000000000,1000000000))
    run = subprocess.run([tool,"--build-resolution-cache",miss],capture_output=True,env=env,check=True)
    assert run.stdout == b"" and run.stderr == b"warning: --build-resolution-cache: no libraries resolved against the run path; no cache written\n"
    assert miss.read_bytes() == src_bytes and miss.stat().st_mtime_ns == 1000000000
    print("nonempty NEEDED and empty directory: different warning; original bytes and mtime")
