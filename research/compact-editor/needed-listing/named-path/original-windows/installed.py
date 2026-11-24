"""Prepare private, runnable pre-fixup copies of three installed Nix package files."""
from pathlib import Path
import shutil
import subprocess
import sys

args = sys.argv[1:]
root, editor = map(Path, args)
root.mkdir()
store = Path("/nix/store")
reference = store / "06vv1xkkvplq5jsbdl7kwacs2ll47myl-patchelf-0.15.2/bin/patchelf"
files = {"patchelf": reference, "zlib": store / "nw9zbfc171gdsali7fcgl6rayfy5ykkx-zlib-1.3.2/lib/libz.so.1.3.2",
         "sqlite": store / "vyjbj4l5msqs1mwdq0wb8q2lmd9m285n-sqlite-3.53.3/lib/libsqlite3.so.3.53.3"}
def call(name, file):
    if name == "patchelf":
        return subprocess.check_output([file, "--version"])
    loader = Path(subprocess.check_output([reference, "--print-interpreter", reference], text=True).strip())
    return subprocess.check_output([loader, "--library-path", loader.parent, root/"call", file,
                                    "zlibVersion" if name == "zlib" else "sqlite3_libversion"])
host = root/"call.c"
host.write_text('#include <dlfcn.h>\n#include <stdio.h>\nint main(int n,char **v){void *h=dlopen(v[1],RTLD_NOW); if(!h){puts(dlerror()); return 1;} const char *(*f)(void)=dlsym(h,v[2]); return !f || puts(f())<0;}\n')
subprocess.run(["cc",host,"-ldl","-o",root/"call"],check=True)
for name, original in files.items():
    if name == "sqlite" and not original.is_file():
        original, = original.parent.glob("libsqlite3.so.*.*.*")
    target = root/name
    shutil.copyfile(original, target)
    target.chmod(0o755)
    previous = subprocess.check_output([reference, "--print-rpath", original], text=True).rstrip()
    subprocess.run([reference, "--set-rpath", "/no-patchelf-profile-provider:" + previous, target], check=True)
    emitted = root/(name+".out")
    subprocess.run([editor, "--shrink-rpath", "--output", emitted, target], check=True)
    assert emitted.read_bytes() != target.read_bytes()
    assert call(name, original) == call(name, target) == call(name, emitted)
    print(name, original, target.stat().st_size, call(name, emitted))
