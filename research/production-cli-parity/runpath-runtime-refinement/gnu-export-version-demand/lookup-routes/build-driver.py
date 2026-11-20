"""Build the independent unversioned dlsym caller with the recorded i386 cross SDK."""
import argparse
import os
from pathlib import Path
import subprocess

options = argparse.ArgumentParser()
options.add_argument("--prefix", type=Path, required=True)
options.add_argument("--out", type=Path, required=True)
args = options.parse_args()
args.out.mkdir(exist_ok=False)
env = dict(os.environ, LD_LIBRARY_PATH=str(args.prefix / "lib/aarch64-linux-gnu"))
tools = args.prefix / "bin"
lib = args.prefix / "i686-linux-gnu/lib"
src = Path(__file__).resolve().with_name("dlsym.c")
obj = args.out / "driver.o"
subprocess.run([tools / "i686-linux-gnu-gcc", "-B" + str(tools) + "/", "-fno-pie",
                "-fno-stack-protector", "-c", src, "-o", obj], env=env, check=True)
subprocess.run([tools / "i686-linux-gnu-ld", "-o", args.out / "dlsym", "-dynamic-linker",
                "/lib/ld-linux.so.2", lib / "crt1.o", lib / "crti.o", obj,
                lib / "libc.so.6", lib / "libc_nonshared.a", lib / "ld-linux.so.2",
                lib / "crtn.o"], env=env, check=True)
