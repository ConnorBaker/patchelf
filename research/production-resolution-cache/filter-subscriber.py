"""Replay original RELATIVE-byte ownership during cached row removal on AArch64 glibc.

The incumbent is fea5bcc0a. A pointer observes one byte of the cache packet after
relocation. Filtering either paths or dependencies can retain that byte and all
foreign records at either of two existing mapped addresses. A client observing
the PT_NOTE address distinguishes the two placements. The optional candidate
must handle both raw-byte subscriptions through its ordinary argv and later BUILD.
"""
import argparse
import ctypes
import os
from pathlib import Path
import runpy
import shutil
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
THEORY = HERE.parents[1] / "theory"
sys.path.insert(0, str(THEORY / "tests"))
from soname import READERS, sections

PACKAGE = runpy.run_path(str(HERE / "package-observation.py"))
CACHE, GNU = b".note.nixos.ldcache", b".note.gnu.build-id"


def cmd(*args, **kwargs):
    return subprocess.run(args, check=True, capture_output=True, **kwargs).stdout


def tables(raw):
    programs, rows = READERS["rows"](raw)
    return programs, sections(raw, rows)


def retarget(raw, delta):
    data = bytearray(raw)
    _, sh = tables(data)
    symbols, names, rels, cache = [sh[k][2] for k in (b".dynsym", b".dynstr", b".rela.dyn", CACHE)]
    cell, = [struct.unpack_from("<Q", data, at+8)[0] for at in range(symbols[4], sum(symbols[4:6]), 24)
             if READERS["spelling"](data, names[4]+struct.unpack_from("<I",data,at)[0]) == b"witness"]
    addend, = [at+16 for at in range(rels[4], sum(rels[4:6]), 24)
               if struct.unpack_from("<QQ",data,at) == (cell,1027)]  # R_AARCH64_RELATIVE
    struct.pack_into("<q", data, addend, cache[3]+delta)
    return data, cache[4]+delta


def residual(raw, use_section):
    data = bytearray(raw)
    programs, sh = tables(data)
    index, hdr, cache = sh[CACHE]
    gnu = sh[GNU][2]
    at, note = next((at,p) for at,p in programs if p[0] == 4 and p[2] <= cache[4] < p[2]+p[5])
    assert note[5] == note[6] == gnu[5]+cache[5]
    assert data[note[2]:cache[4]] == data[gnu[4]:gnu[4]+gnu[5]] and note[3] != gnu[3]
    data[hdr:hdr+64] = bytes(64)
    if index+1 == struct.unpack_from("<H",data,60)[0]:
        struct.pack_into("<H",data,60,index)
    if use_section:
        struct.pack_into("<QQQQQ", data, at+8, gnu[4],gnu[3],gnu[3],gnu[5],gnu[5])
    else:
        struct.pack_into("<QQ", data, at+32, gnu[5],gnu[5])
    return data


def check(root, baseline, reference, candidate, zlib, proof):
    old, moved = root/"original", root/"relocated"
    (old/"lib").mkdir(parents=True)
    shutil.copyfile(zlib, old/"lib/libz.so.1")
    cmd("cc","-shared","-nostdlib","-fPIC","-x","c","/dev/null","-Wl,-soname,libdrop.so","-o",old/"lib/libdrop.so")
    src, cached = old/"source.so", old/"cached.so"
    cmd("cc","-shared","-nostdlib","-fPIC","-Wl,--hash-style=both,--build-id=sha1,--no-as-needed,-rpath,$ORIGIN/lib",
        "-x","c","-","-x","none",zlib,old/"lib/libdrop.so","-o",src,input=b"""
extern unsigned long zlibCompileFlags(void); extern const char *zlibVersion(void);
static unsigned char original=42; volatile unsigned char *witness=&original;
const char *package_version(void){return zlibVersion();}
int package_status(void){return (*witness << 16) | (zlibCompileFlags() & 65535);}
""")
    cmd(baseline,"--build-resolution-cache","--output",cached,src)
    shutil.copytree(old/"lib",moved/"lib")
    fixture = PACKAGE["fixture"]
    cmd("cc",fixture["HERE"]/"call.c","-ldl","-o",root/"call")
    cmd("cc",fixture["SHARED"]/"observe.c","-ldl","-o",root/"observe")
    clean = {k:v for k,v in os.environ.items() if k not in ("LD_LIBRARY_PATH","LD_PRELOAD","LD_AUDIT")}
    env = clean | {"LD_LIBRARY_PATH": str(moved/"lib")}
    flags = ctypes.CDLL(str(zlib)).zlibCompileFlags() & 65535
    def see(file, byte, no_path):
        data = file.read_bytes()
        ps, sh = tables(data)
        now = env if no_path else clean
        version, provider = cmd(root/"call",file,env=now).split()
        assert version == b"1.3.2" and Path(os.fsdecode(provider)).resolve() == (moved/"lib/libz.so.1").resolve()
        assert b"File: libz.so.1" in cmd("readelf","-VW",file) and b"ZLIB_1.2.0.2" in cmd("readelf","-VW",file)
        lines = cmd(root/"observe",file,env=now).splitlines()
        assert int(lines[-1].split()[1]) == (byte << 16) | flags
        disk = [(p[3],data[p[2]:p[2]+p[5]]) for _,p in ps if p[0] == 4]
        assert disk == [(int(r[2],16),bytes.fromhex(r[3].decode())) for r in map(bytes.split,lines) if r[:2] == [b"segment",b"4"]]
        note = sh.get(CACHE)
        return disk, data[note[2][4]:sum(note[2][4:6])] if note else None

    originals, winners = [], []
    for delta,byte in [(12,78),(17,0)]:
        data, watched = retarget(cached.read_bytes(),delta)
        source = moved/f"source-{delta}.so"; source.write_bytes(data); originals.append(source)
        [(va,whole)], packet = see(source,byte,False)
        assert packet and whole.endswith(packet)
        foreign = whole[:-len(packet)]
        # Both globally absent-name and already-pathless cases have unchanged row filters.
        # Explicit path removal nevertheless invalidates the marked pathless source.
        pathless = moved/f"pathless-{delta}.so"; b = bytearray(data)
        rows = READERS["roots"](b,*READERS["rows"](b))[0]
        tag, = [pos-8 for t,_,pos in rows if t == 29]
        struct.pack_into("<QQ",b,tag,24,0); pathless.write_bytes(b)
        for inp in (source,pathless):
            for tool in (baseline,reference,*([candidate] if candidate else [])):
                out = moved/"tested.so"
                cmd(tool,"--remove-needed","absent","--output",out,inp)
                assert out.read_bytes() == inp.read_bytes()
                for operation in (["--remove-rpath"],["--remove-needed","libdrop.so"]):
                    out.write_bytes(b"old destination")
                    result = subprocess.run([tool,*operation,"--output",out,inp],capture_output=True)
                    path_edit = operation == ["--remove-rpath"]
                    if tool == baseline:
                        assert (result.returncode == 0) == (path_edit and byte == 0)
                    else:
                        assert result.returncode == 0
                    if result.returncode:
                        assert out.read_bytes() == b"old destination"
                    else:
                        disk,named = see(out,0 if tool == reference else byte,path_edit or inp == pathless)
                        assert named is None
                        if tool != reference:
                            assert [b for _,b in disk] == [foreign]
                        if tool == candidate:
                            if byte and inp == source:
                                winners.append(moved/f"candidate-{path_edit}.so")
                                shutil.copyfile(out,winners[-1])
                            cmd(tool,*operation,"--build-resolution-cache","--output",out,inp)
                            [(_,stream)],packet = see(out,byte,path_edit or inp == pathless)
                            if path_edit or inp == pathless:
                                assert packet is None and stream == foreign
                            else:
                                assert packet and b"libz.so.1" in packet and b"libdrop.so" not in packet and stream == foreign+packet
                            if byte and inp == source:
                                winners.append(moved/f"candidate-{path_edit}-build.so")
                                shutil.copyfile(out,winners[-1])
        for other in (False,True):
            pre = moved/f"clear-{delta}-{other}.so"; pre.write_bytes(residual(data,other))
            for name,options in [("needed",["--remove-needed","libdrop.so"]),("path",["--remove-rpath"])]:
                base = moved/f"{delta}-{other}-{name}.so"
                cmd(baseline,*options,"--output",base,pre)
                [(start,got)],note = see(base,byte,name=="path")
                assert got == foreign and (start != va) == other and note is None
                assert cmd(baseline,"--print-needed",base).splitlines() == ([b"libz.so.1"] if name=="needed" else [b"libz.so.1",b"libdrop.so"])
                assert cmd(baseline,"--print-rpath",base).strip() == (b"$ORIGIN/lib" if name=="needed" else b"")
                again = base.with_suffix(".built.so"); cmd(baseline,"--build-resolution-cache","--output",again,base)
                [(_,stream)],note = see(again,byte,name=="path")
                if name=="path":
                    assert stream == foreign and note is None
                else:
                    assert note and b"libz.so.1" in note and b"libdrop.so" not in note and stream == foreign+note
                if byte: winners.extend((base,again))
        print(f"{delta}: original file byte {watched} holds {byte}; both residual placements run")
    if proof:
        subprocess.run(["lake","env","lean","--run",HERE/"FilterSubscriber.lean",*originals,*winners],cwd=proof,check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("baseline",type=Path,help="selected native at fea5bcc0a")
    parser.add_argument("reference",type=Path,help="pinned upstream")
    parser.add_argument("--candidate",type=Path)
    parser.add_argument("--theory",type=Path,help="built baseline theory for the original-reader comparison")
    parser.add_argument("--zlib",type=Path,default=PACKAGE["fixture"]["NIX"]/"libz.so.1")
    options = parser.parse_args()
    with TemporaryDirectory(prefix="elf-filter-subscriber-") as directory:
        check(Path(directory),options.baseline.resolve(),options.reference.resolve(),options.candidate and options.candidate.resolve(),options.zlib,options.theory)
