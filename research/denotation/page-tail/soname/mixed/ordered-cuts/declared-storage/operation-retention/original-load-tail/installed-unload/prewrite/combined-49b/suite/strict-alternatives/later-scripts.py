"""Run the four original normal-entry scripts on an already verified VM prefix."""
from pathlib import Path
import hashlib
import os
import shlex
import struct
import subprocess as sp
import sys

repo, sdk, work, old = map(Path, sys.argv[1:])
version = "e3ba641fd944f9e48de95ee4594f7dac63df1f21"
def git(path):
    return sp.check_output(["git","-C",repo,"show",version+":"+path])
# Forward the boxed interpreter ABI to the exact selected editor's POSIX functions.
src = work/"posix.c"
src.write_bytes(git("lean/ffi/posix.c") + b"""
LEAN_EXPORT lean_obj_res lp_patchelf_Patchelf_CLI_readArgumentFile___boxed(
    lean_obj_arg a, lean_obj_arg b, lean_obj_arg w) {
    lean_object *r = patchelf_posix_read_argument_file(a,b);
    lean_dec(a); lean_dec(b); (void)w; return r;
}
LEAN_EXPORT lean_obj_res lp_patchelf_Patchelf_Elf_ResolutionCache_accessBytes___boxed(
    lean_obj_arg a, lean_obj_arg mode, lean_obj_arg dir, lean_obj_arg w) {
    lean_object *r = patchelf_posix_access_bytes(a,lean_unbox_uint32(mode),lean_unbox(dir));
    lean_dec(a); lean_dec(mode); (void)w; return r;
}
""")
ffi = work/"ffi.so"
sp.run(["cc","-shared","-fPIC","-I"+str(sdk.parent/"include"),src,"-o",ffi],check=True)
tool = work/"vm-case"
tool.write_text("#!/bin/sh\nexec "+shlex.join([str(sdk/"lean"),"--load-dynlib="+str(ffi),"--run",str(work/"MainOnly.lean")])+' "$@"\n')
tool.chmod(0o755)
env = dict(os.environ,PATCHELF_BIN=str(tool))
source = work/"hidden.so"
source_data = bytearray((work/"first/60-cli-path-occurrences/source").read_bytes())
source_data[65424], source_data[65432] = 1, 127
source.write_bytes(source_data)
assert hashlib.sha256(source_data).hexdigest() == "7f4c064c28267df8257d299594ae253c7e051c9d8c08c08010edce876de86947"
prior = work/"old-hidden.so"
sp.run([old,"--set-rpath","/s","--output",prior,source],check=True)
def observed_claim(file, offset):
    b = bytearray(file.read_bytes())
    ph, = struct.unpack_from("<Q",b,32)
    n, = struct.unpack_from("<H",b,56)
    row = next(i for i in range(ph,ph+56*n,56) if struct.unpack_from("<I",b,i)[0] == 0x6474e550)
    struct.pack_into("<II6Q",b,row,0x60012345,4,offset,offset+65536,offset+65536,1,1,1)
    edit = work/(file.name+"-"+str(offset))
    edit.write_bytes(b)
    return edit
for off, expected in [(None,"false Except.ok (1, 127)"),(65424,'false Except.error "initial LOAD tail overlaps an owned output"'),(65425,"false Except.ok (1, 127)")]:
    files = [source,prior] if off is None else [observed_claim(f,off) for f in [source,prior]]
    got = sp.check_output([sdk/"lean","--run",Path(__file__).with_name("DormantCells.lean"),*files],env=env,text=True).strip()
    assert got == expected,(off,got)
for case in ["56-cli-flag-driver","59-program-path-bytes","60-cli-path-occurrences","61-cli-program-roles"]:
    path = work/(case+".sh")
    path.write_bytes(git("lean/tests/cases/"+case+".sh"))
    r = sp.run(["sh",path],env=env,capture_output=True)
    issue = r.stderr.decode(errors="replace")
    print(case,hashlib.sha256(path.read_bytes()).hexdigest(),r.returncode,flush=True)
    if case.startswith("61"):
        assert r.returncode and "initial LOAD tail overlaps an owned output" in issue and "'--set-rpath', '/x'" in issue, issue
    else:
        assert r.returncode == 0,issue
