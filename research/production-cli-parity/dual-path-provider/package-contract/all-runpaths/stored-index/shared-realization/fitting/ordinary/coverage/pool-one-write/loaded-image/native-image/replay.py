"""Probe one original-selected file byte in two AArch64 libzstd process images."""
import argparse
import ctypes
import gzip
import hashlib
import json
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
SOURCE = "e7808cb1d5adf241cb251ac0cb0f3b4497f404880aca38338126d740e64d567f"
EDITOR = "e723ae6fde2df65c01f859151ab1155215b98d8e2d99cda6cc013f151d8024ec"
EDITED = "7cb3bc1b3985de149b016e8d6732fa12085b5ddd4c905a8439e820f6fe3362ee"


def sha(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def geometry(path):
    data = path.read_bytes()
    assert data[:6] == b"\x7fELF\x02\x01"
    phoff, = struct.unpack_from("<Q", data, 32)
    step, count = struct.unpack_from("<HH", data, 54)
    ph = [struct.unpack_from("<II6Q", data, phoff+i*step) for i in range(count)]
    loads = [{"index": i, "flags": r[1], "offset": r[2], "vaddr": r[3], "filesz": r[5],
              "memsz": r[6], "align": r[7]} for i,r in enumerate(ph) if r[0] == 1]
    dyn, = [r for r in ph if r[0] == 2]
    entries = []
    for tag, value in struct.iter_unpack("<QQ",data[dyn[2]:dyn[2]+dyn[5]]):
        if tag == 0:
            break
        entries.append((tag,value))
    pool, = [v for t,v in entries if t == 5]
    size, = [v for t,v in entries if t == 10]
    seg, = [r for r in loads if r["vaddr"] <= pool and pool+size <= r["vaddr"]+r["filesz"]]
    return loads, seg["offset"]+pool-seg["vaddr"], size


def rounded_file_aliases(loads, offset, page):
    aliases = []
    for s in loads:
        f, v = s["offset"], s["vaddr"]
        first = f // page * page
        stop = (f+s["filesz"]+page-1) // page * page
        if s["flags"] & 4 and first <= offset < stop:
            assert f % page == v % page
            aliases.append({"index":s["index"], "load_flags":s["flags"], "relative_va":v+offset-f,
                            "nominal_file_extent":f <= offset < f+s["filesz"]})
    return aliases


def inspect_loaded(path, offset, relative):
    class DlInfo(ctypes.Structure):
        _fields_ = [("fname", ctypes.c_char_p), ("fbase", ctypes.c_void_p),
                    ("sname", ctypes.c_char_p), ("saddr", ctypes.c_void_p)]
    dso = ctypes.CDLL(str(path), mode=os.RTLD_NOW | os.RTLD_LOCAL)
    version = dso.ZSTD_versionNumber
    version.restype = ctypes.c_uint
    version.argtypes = []
    dladdr = ctypes.CDLL(None).dladdr
    dladdr.argtypes = [ctypes.c_void_p, ctypes.POINTER(DlInfo)]
    info = DlInfo()
    assert dladdr(ctypes.cast(version, ctypes.c_void_p), ctypes.byref(info)) and Path(os.fsdecode(info.fname)).samefile(path)
    base = info.fbase
    aliases = []
    maps = []
    for row in Path("/proc/self/maps").read_text().splitlines():
        cols = row.split(maxsplit=5)
        if len(cols) != 6 or cols[5] != str(path):
            continue
        stat = path.stat()
        assert int(cols[4]) == stat.st_ino and tuple(int(n,16) for n in cols[3].split(":")) == (os.major(stat.st_dev),os.minor(stat.st_dev))
        start, stop = (int(n,16)-base for n in cols[0].split("-"))
        foff = int(cols[2],16)
        maps.append({"start":start,"stop":stop,"offset":foff,"permissions":cols[1]})
        if cols[1][0] == "r" and foff <= offset < foff+stop-start:
            rel = start+offset-foff
            aliases.append({"relative_va":rel,"permissions":cols[1],"file_offset":offset,
                            "value":ctypes.c_ubyte.from_address(base+rel).value})
    assert any(r["relative_va"] == relative for r in aliases)
    objects = {}
    for name in ("g_debuglevel","g_ZSTD_threading_useless_symbol"):
        obj = ctypes.c_int.in_dll(dso, name)
        meta = DlInfo()
        assert dladdr(ctypes.addressof(obj),ctypes.byref(meta)) and meta.fbase == base
        objects[name] = {"relative_va":ctypes.addressof(obj)-base,"value":obj.value}
    return {"page":os.sysconf("SC_PAGE_SIZE"),"maps":maps,"readable_aliases":aliases,
            "version":version(),"objects":objects}


def test(editor):
    corpus = json.loads(gzip.decompress((HERE.parents[2] / "product-suite/factored-f2c1/corpus.json.gz").read_bytes()))
    row, = [r for r in corpus["files"] if r["sha"] == SOURCE]
    src = Path(row["path"]).resolve()
    assert sha(src) == SOURCE and corpus["native"] == EDITOR and row["commands"]["candidate"]["sha"] == EDITED
    loads, old_pool, length = geometry(src)
    rx, = [r for r in loads if r["flags"] == 5]
    assert rx["filesz"] == rx["memsz"]
    old = src.read_bytes()
    first = next(i for i,b in enumerate(old[old_pool:old_pool+length]) if b != 0)
    offset, relative = rx["offset"]+rx["filesz"]+first, rx["vaddr"]+rx["memsz"]+first
    with tempfile.TemporaryDirectory(prefix="zstd-loaded-byte-") as tmp:
        root = Path(tmp)
        if editor.suffix == ".zst":
            native = root/"patchelf"
            with native.open("xb") as stream:
                subprocess.run(["zstd","-dc",editor],stdout=stream,check=True)
            native.chmod(0o700)
        else:
            native = editor
        assert sha(native) == EDITOR
        out = root/"libzstd.so.1.5.7"
        subprocess.run([native,"--force-rpath","--set-rpath",corpus["request"],"--output",out,src],check=True)
        assert sha(out) == EDITED and sha(src) == SOURCE
        records = {}
        for label,path in [("original",src),("edited",out)]:
            ph, pool, size = geometry(path)
            p = subprocess.run(["/usr/bin/python3","-I","-S",__file__,"--child",path,str(offset),str(relative)],
                               env={"LC_ALL":"C"},cwd="/",check=True,capture_output=True,text=True)
            live = json.loads(p.stdout)
            probe, = [a for a in live["readable_aliases"] if a["relative_va"] == relative]
            byte = path.read_bytes()[offset]
            assert probe["value"] == byte and live["version"] == 10507 and all(r["value"] == 0 for r in live["objects"].values())
            models = {str(ps):rounded_file_aliases(ph,offset,ps) for ps in (4096,16384,65536)}
            assert any(a["relative_va"] == relative for a in models[str(live["page"])])
            large_va, = [a["relative_va"] for a in models["65536"] if a["relative_va"] != relative]
            large_regions = [r for r in live["maps"] if r["start"] <= large_va < r["stop"]]
            live["region_at_other_modeled_64k_address"] = large_regions
            if live["page"] == 4096:
                assert len(live["readable_aliases"]) == 1 and probe["permissions"] == "r-xp"
                assert [r["permissions"] for r in large_regions] == ["---p"]
            records[label] = {"sha":sha(path), "loads":ph,"pool_offset":pool,"pool_size":size,"file_byte":byte,
                              "rounded_load_model":models, "native":live}
        before, after = records["original"], records["edited"]
        assert before["file_byte"] == 0 and after["pool_offset"]+first == offset and after["file_byte"] == old[old_pool+first] != 0
        assert before["native"]["objects"] == after["native"]["objects"]
        return {"editor_sha":EDITOR, "request":corpus["request"], "source":str(src),"original_pool_first_nonzero_index":first,
                "original_rx_end":rx["vaddr"]+rx["memsz"],"probe_relative_va":relative,"probe_file_offset":offset,
                "images":records}


if __name__ == "__main__":
    if len(sys.argv) == 5 and sys.argv[1] == "--child":
        print(json.dumps(inspect_loaded(Path(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]))))
    else:
        parser=argparse.ArgumentParser(description=__doc__)
        parser.add_argument("--native",type=Path,required=True)
        parser.add_argument("--report",type=Path)
        args=parser.parse_args()
        receipt=test(args.native.resolve())
        if args.report:
            args.report.write_text(json.dumps(receipt,indent=2)+"\n")
        print([(key,r["native"]["readable_aliases"]) for key,r in receipt["images"].items()])
