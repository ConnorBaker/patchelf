"""Compare the two source-matched broader releases on a retained MIPS object and the next public dependency edit."""
import argparse
import hashlib
import os
from pathlib import Path
import resource
import runpy
import struct
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
inputs = runpy.run_path(str(HERE / "copied-pool-guest.py"))
ROOT = inputs["roles"]["root"]
PRINT = ["--print-interpreter", "--print-rpath", "--print-needed"]
SET = ["--page-size", "4096", "--set-interpreter", inputs["interp"], "--set-rpath", inputs["path"]]
RENAME = ["--replace-needed", "libc.so.6", "libc-priv.so.6"]
OLD = b"/lib/ld.so.1\n\nlibc.so.6\n"
NEW = (inputs["interp"] + "\n" + inputs["path"] + "\nlibc.so.6\n").encode()
START = b"original destination"
PAIRS = {"6d44a4884820": "28e1c7094c66", "e614e3c5ad5e": "134b8b28b3d1"}


def digest(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()[:12]


def call(work, *argv, rc=0, env=None):
    p = subprocess.run(argv, cwd=work, env=env, capture_output=True, timeout=45)
    assert p.returncode == rc, (argv,p.returncode,p.stdout,p.stderr)
    return p


def mapped_pool(file):
    data = file.read_bytes()
    at, = struct.unpack_from("<I", data, 28)
    width, n = struct.unpack_from("<HH", data, 42)
    rows = [struct.unpack_from("<8I", data, at+i*width) for i in range(n)]
    va = 0x4003a8
    def in_world(page):
        origins = []
        for tag,pos,base,_,size,mem,flags,_ in rows:
            if tag != 1 or not size or va < base // page * page or va+133 > (base+size+page-1)//page*page: continue
            assert pos % page == base % page and flags & 4
            assert va+133 <= base+size or mem == size
            origins.append(pos+va-base)
        assert origins and 0 <= origins[-1] <= len(data)-133
        return data[origins[-1]:origins[-1]+133]
    answer = in_world(4096)
    if all((pos-base) % 65536 == 0 for tag,pos,base,*_ in rows if tag == 1):
        assert in_world(65536) == answer
    return answer


def repeated(work, tool, pair):
    raw = pair.read_bytes()
    for printed in [False, True]:
        for explicit in [False, True]:
            source, dest, link = (work/n for n in ["repeat-source","repeat-destination","repeat-link"])
            link.unlink(missing_ok=True)
            source.write_bytes(raw)
            dest.write_bytes(START)
            target = dest if explicit else source
            os.link(target, link)
            os.utime(target, ns=(1600000000000000000,)*2)
            st = target.stat()
            p = call(work, tool, *(PRINT if printed else []), *SET, *(["--output",dest] if explicit else []), source)
            assert p.stdout == (NEW if printed else b"") and link.read_bytes() == raw
            assert st.st_ino == link.stat().st_ino == target.stat().st_ino
            assert (target.stat().st_mtime_ns != st.st_mtime_ns) == explicit


def exercise(work, args):
    reader = work / "read"
    reader.mkdir()
    run, env = inputs["roles"]["build_readers"](reader,args.lean)
    read = [args.lean,"-DwarningAsError=true","--run",HERE/"RoleReadCheck.lean"]
    root = work/"guest"
    (root/"lib").mkdir(parents=True)
    (root/"lib/ld.so.1").symlink_to(args.kit/"ld.so.1")
    (root/inputs["interp"].lstrip("/")).symlink_to("ld.so.1")
    (root/"foo").mkdir()
    (root/"foo/libc.so.6").symlink_to(args.kit/"libc.so.6")
    private = root/"foo/libc-priv.so.6"
    qemu = [args.kit/"qemu-mipsel","-L",root,"-U","LD_LIBRARY_PATH","-U","LD_BIND_NOW"]
    def run_guest(src, value, initial=False):
        src.chmod(0o755)
        for eager in ([], ["-E","LD_BIND_NOW=1"]):
            call(work,*qemu,*eager,*(["-E","LD_LIBRARY_PATH=/foo"] if initial else []),src,rc=value)

    for delta in [0,1]:
        src = work/f"full-{delta}"
        inputs["guest"](work/"main",936+delta)
        inputs["roles"]["inputs"]["declared_object"](work/"main",src,936,133)
        if delta == 0:
            assert digest(src) == "be45c597fff4"
        expected = 95*delta
        original = mapped_pool(src)
        run_guest(src,expected,True)
        separate = work/"separate"
        run(*read,"emit-pair",src,separate,env=env)
        run_guest(separate,expected)
        assert len(separate.read_bytes()) == 8975 and mapped_pool(separate) == original
        for f in [src,separate]:
            renamed = work/"reference-successor"
            call(work,args.upstream,*RENAME,"--output",renamed,f)
            private.symlink_to(args.kit/"libc.so.6")
            run_guest(renamed,0,f == src)
            assert sum(x!=y for x,y in zip(original,mapped_pool(renamed))) == 122
            private.unlink()
            run_guest(renamed,127,f == src)
        if delta: continue
        for tool in [args.historical,args.current]:
            pair, renamed = work/"broader-pair", work/"broader-rename"
            assert call(work,tool,*PRINT,*SET,"--output",pair,src).stdout == OLD
            assert digest(pair) == PAIRS[digest(tool)] and mapped_pool(pair) == original
            run(*read,"fresh",src,pair,inputs["interp"],env=env)
            run_guest(pair,0)
            syms = call(work,"readelf","-sW",pair).stdout
            value = b"00400154" if tool == args.historical else b"00420140"
            assert any(value in l and l.rstrip().endswith(b" .interp") for l in syms.splitlines())
            repeated(work,tool,pair)
            repeated(work,args.upstream,pair)
            assert call(work,tool,*PRINT,*SET,*RENAME,"--output",renamed,pair).stdout == NEW
            assert call(work,tool,"--print-needed",renamed).stdout == b"libc-priv.so.6\n"
            assert mapped_pool(renamed) == original
            private.symlink_to(args.kit/"libc.so.6")
            run_guest(renamed,0)
            private.unlink()
            run_guest(renamed,127)
            dest = work/"reference-refusal"
            dest.write_bytes(START)
            p = call(work,args.upstream,*RENAME,"--output",dest,pair,rc=-6)
            assert b"lastReplaced + 1 < shdrs.size()" in p.stderr and dest.read_bytes() == START
            print(digest(tool),digest(src),digest(pair),digest(renamed))


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for n in ["historical","upstream","kit","lean"]:
        p.add_argument("--"+n,required=True,type=Path)
    p.add_argument("--current",type=Path,default=ROOT/"editor/.lake/build/bin/patchelf")
    args = p.parse_args()
    resource.setrlimit(resource.RLIMIT_CORE,(0,0))
    with TemporaryDirectory(prefix="patchelf-broad-readings-") as directory:
        exercise(Path(directory),args)
