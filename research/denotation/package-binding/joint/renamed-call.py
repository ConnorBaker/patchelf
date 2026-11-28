"""Rename one called symbol in a private Nix libpng and zlib, then move the package again."""
import argparse
from pathlib import Path
import re
import runpy
import shutil
import struct
import sys
from tempfile import TemporaryDirectory

P = runpy.run_path(str(Path(__file__).with_name("nix-libpng.py")))
ROOT, cmd = P["ROOT"], P["cmd"]
sys.path.insert(0,str(ROOT / "editor/tests"))
from comparison import sections
BROADER = ROOT / "editor/.lake/build/bin/patchelf"
SELECTED = ROOT / "theory/.lake/build/bin/patchelf-theory"
GLIBC = Path("/nix/store/nhphqkv18x8fpf3flz0bsm1h554pawn7-glibc-2.44-57/lib")
LOADER = [GLIBC / "ld-linux-aarch64.so.1", "--library-path", GLIBC]
OLD, NEW = "inflate", "Inflate"
RETAINED = [("inflateReset2", "ZLIB_1.2.3.4")]


def entry(file, symbol):
    """Resolve the runtime JUMP_SLOT and check its index against DYNSYM and VERSYM."""
    rel = cmd("readelf", "-WrD", file).stdout
    (target, info), = re.findall(r"^([0-9a-f]+)\s+([0-9a-f]+) R_AARCH64_JUMP_SLOT\s+\S+ "+symbol+r" \+ 0$", rel, re.M)
    dynsym = cmd("readelf", "--dyn-syms", "-W", file).stdout
    (ordinal, value), = re.findall(r"^\s*(\d+): ([0-9a-f]+)\s+\d+ FUNC\s+GLOBAL DEFAULT\s+\S+ "+symbol+"$", dynsym, re.M)
    n = int(ordinal)
    assert n == int(info,16) >> 32
    data = file.read_bytes()
    rows = sections(data)[2]
    version, = (s for s in rows if s[1]==0x6fffffff and rows[s[6]][1]==11)
    version_word, = struct.unpack_from("<H", data, version[4]+2*n)
    return n, int(value,16), int(target,16), version_word


def actual_call(work, req, zlib, name, self_binding=None):
    p = P["observe"](work, req, zlib, name, LOADER, RETAINED)
    assert p["zlib"] == "1.3.1" and p["rgba"] == "112233ff"
    if self_binding is None:
        _, value, slot, _ = entry(zlib, name)
        target = value
    else:
        value, slot, target = self_binding
    # These shared objects have a file-offset-zero mapping at virtual address zero.
    # Break at the exported machine address, also when GDB's static symbol kept its old name.
    commands = ["set auto-load off", "set debuginfod enabled off", "set breakpoint pending on",
                "tbreak png_read_IDAT_data", "run",
                "python rows = [s.split() for s in gdb.execute('info proc mappings',to_string=True).splitlines()]",
                f"python base = next(int(s[0],16) for s in rows if len(s)>=5 and s[-1]=={str(zlib)!r} and int(s[3],16)==0)",
                f"python assert int(gdb.parse_and_eval('*(unsigned long *)%#x' % (base+{slot}))) == base+{target}",
                f"python gdb.execute('tbreak *%#x' % (base+{value}))", "continue", "bt 2", "continue"]
    script = work / "entry.gdb"
    script.write_text("\n".join(commands)+"\n")
    log = cmd("gdb","-nx","-batch","-x",script,"--args",*LOADER,work/"reader",req,work/"pixel").stdout
    assert re.search(r"^#0 .* from "+re.escape(str(zlib))+r"\n#1 .* in png_read_IDAT_data \(\) from "+re.escape(str(req)), log, re.M)
    assert "exited normally" in log


def paths(folder, name=P["NEW"]):
    (folder / "lib").mkdir(parents=True)
    return folder/"libpng.so", folder/"lib"/name


def stale_self(work, req, zlib, original_ordinal):
    """Restore the old ordinal in just the provider's own changed JUMP_SLOT."""
    bad_req, bad_zlib = paths(work/"stale-self")
    shutil.copyfile(req,bad_req)
    ordinal, value, slot, _ = entry(zlib,NEW)
    data = bytearray(zlib.read_bytes())
    row = struct.pack("<QQq",slot,(ordinal << 32) + 1026,0)
    assert data.count(row) == 1 and (ordinal,original_ordinal)==(61,68)
    at = data.index(row) + 12
    struct.pack_into("<I",data,at,original_ordinal)
    assert sum(x!=y for x,y in zip(data,zlib.read_bytes())) == 1
    bad_zlib.write_bytes(data)
    _, target, stale_slot, _ = entry(bad_zlib,"gzeof")
    assert stale_slot == slot
    actual_call(work,bad_req,bad_zlib,NEW,(value,slot,target))
    print(f"upstream provider byte {at}: relative runtime GOT[{slot:#x}] changes {value:#x} to {target:#x}", P["sha"](bad_zlib))


def replay(work, upstream, candidate):
    assert P["sha"](P["SOURCE"]) == "50cbb5f61ae933e02f53fef3f5135171cda9b134c7074a6635acf537e94ffdbf"
    assert P["sha"](P["ALTERNATE"]) == "35fdab7e22bb69b92d62f390a28b2c13c64b6500527a0eeba701a7e0c101e246"
    P["pixel_reader"](work)
    src, original_z = paths(work/"original")
    cmd(BROADER,*P["ARGS"],"--output",src,P["SOURCE"])
    shutil.copyfile(P["ALTERNATE"],original_z)
    assert entry(src,OLD) == (15,0,0x4fbd0,0) and entry(original_z,OLD) == (68,0xb524,0x2fe70,1)
    metadata = P["fields"](src)
    assert P["NEW"] in metadata["version_needs"] and "ZLIB_1.2.3.4" in metadata["version_needs"]
    actual_call(work,src,original_z,OLD)
    print("original hashes", P["sha"](src), P["sha"](original_z))
    names = work/"rename"
    names.write_text(f"{OLD} {NEW}\n")
    editors = [("upstream",upstream),("broader",BROADER)]
    for label, editor in editors + ([("candidate",None)] if candidate else []):
        req, zlib = paths(work/label)
        for source, out in [(src,req),(original_z,zlib)]:
            if editor:
                cmd(editor,"--rename-dynamic-symbols",names,"--output",out,source)
            else:
                shutil.copyfile(candidate/out.relative_to(work/label),out)
        assert P["fields"](req) == metadata
        sites = entry(req,NEW), entry(zlib,NEW)
        assert sites[0][1:] == entry(src,OLD)[1:] and sites[1][1:] == entry(original_z,OLD)[1:]
        actual_call(work,req,zlib,NEW)
        if label == "upstream":
            stale_self(work,req,zlib,entry(original_z,OLD)[0])
        for bad, target, expected in [(src,req,OLD),(original_z,zlib,NEW)]:
            saved = target.rename(target.with_suffix(".saved"))
            shutil.copyfile(bad,target)
            failed = cmd(*LOADER,work/"reader",req,work/"pixel",check=False)
            assert failed.returncode == 3 and f"undefined symbol: {expected}" in failed.stderr
            saved.replace(target)
        for role, follow in [*editors,("theory",SELECTED)]:
            client, provider = paths(work/(label+"-then-"+role),"nextz.so")
            shutil.copyfile(zlib,provider)
            cmd(follow,"--replace-needed",P["NEW"],provider.name,"--output",client,req)
            fields = P["fields"](client)
            for k in ("needed","version_needs"):
                assert fields[k] == [provider.name if n==P["NEW"] else n for n in metadata[k]]
            assert entry(client,NEW) == sites[0]
            assert P["observe"](work,client,provider,NEW,LOADER,RETAINED)["zlib"] == "1.3.1"
        print(label, "requester and provider (ordinal, value, JUMP_SLOT, versym)", sites, "hashes", P["sha"](req),P["sha"](zlib))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--upstream", type=Path, help="pinned C++ executable, built from Git by default")
    parser.add_argument("--candidate", type=Path, help="precomputed private outputs libpng.so and lib/pkgz.so.1")
    args = parser.parse_args()
    with TemporaryDirectory(prefix="patchelf-nix-renamed-call-") as tmp:
        w = Path(tmp)
        tools = w/"tools"
        tools.mkdir()
        reference = args.upstream.resolve() if args.upstream else P["upstream"](tools)
        replay(w,reference,args.candidate.resolve() if args.candidate else None)
