"""Replay the matched CLI/reader/guest cases in a fresh directory."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from generate import case

ROOT = Path(__file__).resolve().parent
PINS = ["7a632c231", "dba9118e"]
CASES = ["unused", "weak", "indexed", "aux", "file"]

def digest(data):
    return hashlib.sha256(data).hexdigest()

def main():
    p = argparse.ArgumentParser(description=__doc__)
    for opt in ["repo","lean","seven","general","qemu","as","ld","syslib"]:
        p.add_argument("--"+opt, required=True, type=Path)
    a = p.parse_args()
    def run(args, **kw):
        return subprocess.run(args, capture_output=True, check=True, **kw)
    source = run(["git","-C",a.repo,"show","2b4b49d3:tests/no-rpath-prebuild/no-rpath-i386"]).stdout
    assert digest(source) == "abdb6ce248db3287480d717f258fa270b4d3c4bf46754e0b2fa9a69c4f760f70"
    with tempfile.TemporaryDirectory() as temp:
        t = Path(temp)
        sysroot = t / "sysroot"
        lib = sysroot / "lib"
        lib.mkdir(parents=True)
        for f in ["ld-linux.so.2","libc.so.6"]:
            shutil.copy2(a.syslib/f,lib/f,follow_symlinks=True)
        run([getattr(a,"as"),"--32","-o",t/"hook.o",ROOT/"hook.S"])
        hook = t/"hook.so"
        run([a.ld,"-m","elf_i386","-shared","--hash-style=sysv","-soname","hook.so","-o",hook,t/"hook.o"])
        run([sys.executable,ROOT/"hook.py",hook])
        for k in CASES:
            src = t/k
            src.write_bytes(case(source,k))
            src.chmod(0o755)
        def edit(arg):
            pin,libs,k = arg
            env = dict(os.environ, LEAN_PATH=str(libs.resolve()))
            src,out = t/k,t/(k+"."+pin)
            run([a.lean,"--run",ROOT/"Driver.lean","--set-os-abi","linux","--force-rpath",
                 "--set-rpath",".6","--output",out,src], env=env)
            before = src.read_bytes()
            assert out.read_bytes() == before[:7]+bytes([3])+before[8:] and before[7] == 0
            run([a.lean,"-DwarningAsError=true","--run",ROOT/"Observers.lean",k,src,out],env=env)
        with ThreadPoolExecutor(max_workers=4) as work:
            list(work.map(edit,[(pin,libs,k) for pin,libs in zip(PINS,[a.seven,a.general]) for k in CASES]))
        result = {"source":digest(source),"provider":digest(hook.read_bytes()),
                  "guest":{p.name:digest(p.read_bytes()) for p in lib.iterdir()},"cases":{}}
        for k in CASES:
            src,out = t/k,t/(k+"."+PINS[0])
            data = {"original":digest(src.read_bytes()),"output":digest(out.read_bytes()),"guest":[]}
            for program in [src,out]:
                for preload in [False,True]:
                    args = [a.qemu,"-L",sysroot,"-E","LD_LIBRARY_PATH="+str(lib)]
                    if preload:
                        args += ["-E","LD_PRELOAD="+str(hook)]
                    r = subprocess.run(args+[program],env={"LC_ALL":"C"},capture_output=True)
                    data["guest"].append([r.returncode,r.stdout.decode("ascii")])
                    if k in ["weak","indexed","unused"]:
                        expected = b"HOOK\n" if (k in ["weak","indexed"] and program==src and preload) else b""
                        assert (r.returncode,r.stdout,r.stderr)==(0,expected+b"Hello world\n",b"")
                    elif k=="aux":
                        version=b"ELF\x01\x01\x01"+(b"" if program==src else b"\x03")
                        assert r.returncode==1 and b"version `"+version+b"' not found" in r.stderr
                    else:
                        assert r.returncode==127 and b"needed != NULL" in r.stderr
            result["cases"][k]=data
        print(json.dumps(result,indent=2,sort_keys=True))

if __name__ == "__main__":
    main()
