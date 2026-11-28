"""Read the requester-local Vernaux flag at the actual api JUMP_SLOT on AArch64 glibc."""
import hashlib
import json
import os
from pathlib import Path
import runpy
import shutil
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
HARNESS = runpy.run_path(str(HERE/"version-index.py"))
GUEST = """
import ctypes as c, json, os, sys
h = c.CDLL(sys.argv[1], mode=int(sys.argv[2]))
print('loaded', h.second_need(), flush=True)
answer = h.answer()
dl = c.CDLL(None)
info = (c.c_void_p*4)()
assert dl.dladdr(c.cast(h.answer,c.c_void_p), c.byref(info))
base = info[1]
named = c.CDLL("libhiapi.so",mode=os.RTLD_NOLOAD)
lm = c.POINTER(c.c_void_p)()
assert dl.dlinfo(c.c_void_p(named._handle),2,c.byref(lm)) == 0
actual = []
for slot in (0x20000,0x20008):
    target = c.c_void_p.from_address(base+slot).value
    assert dl.dladdr(c.c_void_p(target), c.byref(info))
    actual.append((os.fsdecode(c.string_at(info[0])),target-info[1]))
print(json.dumps([answer,os.fsdecode(c.string_at(lm[1])),actual]))
"""


def run(w, editor):
    original, roots = HARNESS["prepare"](w)
    aux, nominal = HARNESS["AUX"], HARNESS["NOMINAL"]
    struct.pack_into("<Q", original, roots[0x6ffffff0]+8, nominal)
    clean_env = {k:v for k,v in os.environ.items() if not k.startswith("LD_")}
    files = {}
    for key in (15,29):
        for hidden in (False,True):
            bits = key | (0x8000 if hidden else 0)
            if key == 15:
                data = bytearray(original)
                struct.pack_into("<H", data, aux, bits)
                src = w/f"original-{bits}"
                src.write_bytes(data)
                out = w/f"run-{bits}"
                subprocess.run([editor,"--set-rpath","$ORIGIN/new","--output",out,src],check=True)
                assert subprocess.check_output([editor,"--print-rpath",out]) == b"$ORIGIN/new\n"
            else:
                # Same local-key transposition for both imports; carry this occurrence's hidden bit.
                data = bytearray(files[15,hidden].read_bytes())
                for p in (nominal+2,nominal+4):
                    assert struct.unpack_from("<H",data,p)[0] == 15
                    struct.pack_into("<H",data,p,key)
                struct.pack_into("<H",data,aux,bits)
                out = w/f"run-{bits}"
                out.write_bytes(data)
            files[key,hidden] = out
        pair = [files[key,h].read_bytes() for h in (False,True)]
        assert len(pair[0]) == len(pair[1])
        assert [i for i,(a,b) in enumerate(zip(*pair)) if a != b] == [aux+1]
        print(key, [hashlib.sha256(b).hexdigest() for b in pair], flush=True)

    cfile = w/"mixed.c"
    cfile.write_text('int api(void){return 73;} int anchor1(void){return 61;}\n'
                     '__asm__(".symver anchor1,anchor@@VERS_1");\n')
    preload = w/"interposer.so"
    direct = w/"mixed-direct.so"
    for target, soname in [(preload,preload.name),(direct,"libhiapi.so")]:
        subprocess.run(["cc","-nostdlib","-shared","-fPIC",cfile,
                        f"-Wl,--version-script={w}/versions,-soname,{soname}","-o",target], check=True)
        symbols = subprocess.check_output(["readelf","--dyn-syms","-W",target]).splitlines()
        assert any(line.endswith(b" api") for line in symbols) and any(line.endswith(b" anchor@@VERS_1") for line in symbols)
    tools = runpy.run_path(str(HERE/"symbol-rename.py"))
    env = tools["compile_cached"](w, provider=True)
    lean = tools["SDK"]/"lean"
    shutil.copyfile(HERE/"GnuProvider.lean",w/"GnuProvider.lean")
    subprocess.run([lean,"-DwarningAsError=true","-o","GnuProvider.olean","GnuProvider.lean"],cwd=w,env=env,check=True)
    model = subprocess.check_output([lean,"-DwarningAsError=true",HERE/"VernauxFallback.lean"],cwd=w,env=env,text=True)
    predictions = {}
    for line in model.splitlines():
        phase, bits, world, *outcomes = line.split()
        predictions[phase,int(bits),world] = outcomes
    for where in ("exact","preloaded","sole"):
        if where == "sole":
            for sub in ("old", "new"):
                shutil.copyfile(direct,w/sub/"libhiapi.so")
        env = clean_env | ({"LD_PRELOAD":str(preload)} if where=="preloaded" else {})
        phases = [(("run",key,h),file) for (key,h),file in files.items()]
        phases += [(("original",15,h),w/f"original-{15 + (0x8000 if h else 0)}") for h in (False,True)]
        for (phase,key,hidden), file in phases:
            for mode in (os.RTLD_LAZY, os.RTLD_NOW):
                p = subprocess.run([sys.executable,"-c",GUEST,file,str(mode)],env=env,capture_output=True)
                prediction = predictions[phase,key + (0x8000 if hidden else 0),where]
                if where == "sole" and hidden:
                    assert prediction == ["missing"]
                    assert b"undefined symbol: api, version VERS_1" in p.stderr
                    assert (p.returncode,p.stdout) == ((127,b"loaded 61\n") if mode==os.RTLD_LAZY else (1,b""))
                else:
                    fallback = where != "exact" and not hidden
                    assert p.returncode == 0 and p.stdout.splitlines()[0] == b"loaded 61", p.stderr
                    answer, owner, targets = json.loads(p.stdout.splitlines()[1])
                    source_dir = "old" if phase == "original" else "new"
                    assert Path(owner).samefile(w/source_dir/"libhiapi.so") and answer == (73 if fallback else 35)
                    named = 2 if where == "sole" else 0
                    observed = []
                    for defining, offset in targets:
                        obj = 1 if Path(defining).samefile(preload) else named
                        assert obj == 1 or Path(defining).samefile(owner)
                        observed.append(f"{named}/{obj}/{offset}")
                    assert prediction == observed, (file,where,prediction,observed)
    print("Both keys and binding modes agree. Exact 35/35; interposed 73/35; sole fallback 73/undefined.")
    return files


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as work:
        run(Path(work), Path(sys.argv[1]).resolve())
