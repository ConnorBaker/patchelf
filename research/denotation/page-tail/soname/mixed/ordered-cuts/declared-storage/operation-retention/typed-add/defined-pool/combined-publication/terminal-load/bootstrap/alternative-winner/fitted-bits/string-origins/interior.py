"""Move an original path into the interior of a longer ELF string on AArch64 Linux."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import runpy
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
common = runpy.run_path(str(HERE / "upstream.py"))


def observe(path, alias):
    path.chmod(0o755)
    env = common["clean_env"]()
    proc = subprocess.run([path], env=env, capture_output=True, timeout=5)
    same = subprocess.run([sys.executable, "-IS", "-c", common["ALIAS_PROBE"], path, alias],
                          env=env, capture_output=True, timeout=5)
    payloads = """import ctypes,hashlib,sys
d=ctypes.CDLL(sys.argv[1])
for name,n in [('_start',96),('sampled',1)]:
    print(hashlib.sha256(bytes((ctypes.c_uint8*n).in_dll(d,name))).hexdigest())
"""
    objects = subprocess.check_output([sys.executable,"-IS","-c",payloads,path],env=env,text=True).splitlines()
    table = subprocess.check_output(["readelf", "-dW", path], text=True)
    return {"entry": proc.returncode, "oldAlias": same.returncode, "loadedObjectSHA256": objects,
            "names": [s.split("[")[-1].removesuffix("]") for s in table.splitlines()
                      if "(SONAME)" in s or "(RUNPATH)" in s or "(RPATH)" in s],
            "size": path.stat().st_size, "sha256": hashlib.sha256(path.read_bytes()).hexdigest()}


def opened_byte_offset(data, address):
    phoff, = struct.unpack_from("<Q", data, 32)
    size, count = struct.unpack_from("<HH", data, 54)
    # This fixture has one PT_LOAD whose declared file range covers the operand.
    loads = [struct.unpack_from("<II6Q",data,phoff+i*size) for i in range(count)]
    owner, = [h for h in loads if h[0] == 1 and h[3] <= address < h[3]+h[5]]
    return owner[2]+address-owner[3]


def restore_section_order(src, out, only=None):
    # Both fixtures have the same 11 uniquely named sections and no sh_info index.
    def sections(data):
        base, = struct.unpack_from("<Q",data,40)
        stride,count,strings = struct.unpack_from("<HHH",data,58)
        assert stride == 64 and count == 11
        rows = [list(struct.unpack_from("<IIQQQQIIQQ",data,base+i*stride)) for i in range(count)]
        pool = rows[strings][4]
        names = [bytes(data[pool+r[0]:data.index(0,pool+r[0])]) for r in rows]
        assert len(set(names)) == count and all((r[2] & 0x40) == 0 for r in rows)
        return base,rows,names
    _,_,old = sections(src)
    base,rows,names = sections(out)
    assert set(old) == set(names)
    order = list(old) if only is None else list(names)
    for name in only or []:
        i, j = order.index(name), old.index(name)
        order[i], order[j] = order[j], order[i]
    mapping = [order.index(name) for name in names]
    data = bytearray(out)
    for i,r in enumerate(rows):
        assert r[1] in (0,1,3,5,6,8,11,0x6ffffff6)
        r[6] = mapping[r[6]]
        if r[1] == 11:
            for pos in range(r[4],r[4]+r[5],r[9]):
                shndx, = struct.unpack_from("<H",data,pos+6)
                struct.pack_into("<H",data,pos+6,mapping[shndx])
        struct.pack_into("<IIQQQQIIQQ",data,base+64*mapping[i],*r)
    struct.pack_into("<H",data,62,order.index(b".shstrtab"))
    return data


def prepare(original, proposal, label, editors, lean, work, alias):
    dest = work / (label+"-prepared")
    dest.write_bytes(b"sentinel")
    env = common["clean_env"]() | {"LEAN_PATH": str(editors["indexed"])}
    p = subprocess.run([lean,"--run",HERE/"Prepare.lean",original,proposal,"x",dest],
                       capture_output=True,env=env,timeout=30)
    row = {"status": p.returncode, "diagnostic": p.stderr.decode().strip()}
    if p.returncode:
        assert dest.read_bytes() == b"sentinel"
    else:
        row["published"] = observe(dest,alias)
    return row


def replay(work, editors, vm, lean):
    generate = runpy.run_path(str(HERE.parent.parent / "replay.py"))["generate"]
    original = bytearray(generate(work).read_bytes())
    pool = 0x138
    assert original[pool+16:pool+44] == b"libsample.so\0/original/long\0"
    original[pool+28] = ord("!")
    results = {}
    for label, idx in [("disjoint", 8), ("enclosing", 16)]:
        data = bytearray(original)
        struct.pack_into("<Q", data, 0x1a0, idx)
        alias = bytes(data[pool+idx:data.index(0,pool+idx)]).decode()
        src = work/label
        src.write_bytes(data)
        result = {"original": observe(src, alias)}
        assert result["original"]["entry"] == result["original"]["oldAlias"] == 0
        # Direct comparison confined to the old path and its active mode.
        # Bit 3 of ASCII P equals the original r; X would change the native exit.
        out = bytearray(data)
        assert struct.unpack_from("<QQ", out, 0x1b8) == (15,29)
        struct.pack_into("<Q", out, 0x1b8, 29)
        out[pool+29:pool+44] = b"x\0P"+b"X"*11+b"\0"
        fixed = work/(label+"-fixed")
        fixed.write_bytes(out)
        result["fixed"] = observe(fixed, alias)
        assert result["fixed"]["entry"] == 0
        assert result["fixed"]["oldAlias"] == (0 if label == "disjoint" else 1)
        if "indexed" in editors:
            result["prepared"] = prepare(src,fixed,label,editors,lean,work,alias)
        for name, editor in editors.items():
            env = common["clean_env"]()
            if name == "indexed":
                cmd = [lean, "--run", vm]
                env["LEAN_PATH"] = str(editor)
            else:
                if editor.suffix == ".zst":
                    binary = work/"editor"
                    subprocess.run(["zstd","-qfd",editor,"-o",binary],check=True)
                    binary.chmod(0o755)
                else:
                    binary = editor
                assert hashlib.sha256(binary.read_bytes()).hexdigest() == common["PINS"][name]
                cmd = [binary]
            dest = work/(label+"-"+name)
            dest.write_bytes(b"sentinel")
            p = subprocess.run([*cmd,"--set-rpath","x","--output",dest,src],env=env,capture_output=True,timeout=30)
            row = {"status":p.returncode,"diagnostic":p.stderr.decode().strip()}
            if p.returncode == 0:
                row["published"] = observe(dest,alias)
            else:
                assert dest.read_bytes() == b"sentinel"
            if name == "upstream" and label == "enclosing" and p.returncode == 0:
                moved = bytearray(dest.read_bytes())
                address = 0x400157
                off = opened_byte_offset(moved,address)
                old = opened_byte_offset(data,address)
                before = moved[off]
                moved[off] = (before & ~8) | (data[old] & 8)
                changed = work / "moved-bit"
                changed.write_bytes(moved)
                result["movedBit"] = {"fileOffset":off,"before":before,"after":moved[off],
                                      "native":observe(changed,alias)}
                if "indexed" in editors:
                    result["movedBit"]["prepared"] = prepare(src,changed,"moved-bit",editors,lean,work,alias)
                # The exported object starts at the value word of DYNAMIC row 7.
                # Try inserting the single path among the unchanged nonpath rows.
                table = 0x198
                rows = []
                for i in range(15):
                    tag, value = struct.unpack_from("<QQ",moved,table+i*16)
                    if tag == 0:
                        break
                    rows.append((tag,value))
                path_row, = [r for r in rows if r[0] == 29]
                nonpath = [r for r in rows if r[0] != 29]
                if "indexed" in editors:
                    old_order = work / "unchanged-row-position"
                    old_order.write_bytes(restore_section_order(data,moved))
                    result["unmovedRow"] = prepare(src,old_order,"unchanged-row-position",editors,lean,work,alias)
                placements = []
                for i in range(len(nonpath)+1):
                    proposed = bytearray(moved)
                    for k, pair in enumerate(nonpath[:i]+[path_row]+nonpath[i:]):
                        struct.pack_into("<QQ",proposed,table+k*16,*pair)
                    if proposed[0x210:0x270] != data[0x210:0x270]:
                        continue
                    candidate = work / ("row-"+str(i))
                    candidate.write_bytes(proposed)
                    check = {"position":i,"native":observe(candidate,alias)}
                    if "indexed" in editors:
                        check["prepared"] = prepare(src,candidate,"row-"+str(i),editors,lean,work,alias)
                    ordered = work / ("ordered-"+str(i))
                    ordered.write_bytes(restore_section_order(data,proposed))
                    check["orderedSections"] = observe(ordered,alias)
                    if "indexed" in editors:
                        check["preparedOrdered"] = prepare(src,ordered,"ordered-"+str(i),editors,lean,work,alias)
                        for kind, subset in [("dynsymOnly",[b".dynsym"]), ("ownersOnly",[b".dynamic", b".bss"])]:
                            variant = work / kind
                            variant.write_bytes(restore_section_order(data,proposed,subset))
                            check[kind] = {"native":observe(variant,alias),
                                           "prepared":prepare(src,variant,kind,editors,lean,work,alias)}
                        missed = bytearray(ordered.read_bytes())
                        missed[off] = before
                        unchecked_bit = work / "unprotected-bit"
                        unchecked_bit.write_bytes(missed)
                        check["withoutBit"] = prepare(src,unchecked_bit,"unprotected-bit",editors,lean,work,alias)
                    placements.append(check)
                result["matchingObject"] = placements
            result[name] = row
        assert src.read_bytes() == data
        results[label] = result
    return results


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("upstream","selected"):
        parser.add_argument(key,type=lambda s: Path(s).resolve())
    parser.add_argument("--indexed",type=Path)
    parser.add_argument("--main",type=Path)
    parser.add_argument("--lean",type=Path)
    args = parser.parse_args()
    editors = {"upstream":args.upstream,"selected":args.selected}
    if args.indexed:
        if not args.lean or not args.main:
            parser.error("--indexed needs the matching --main and --lean")
        editors["indexed"] = args.indexed.resolve()
    with tempfile.TemporaryDirectory(prefix="interior-elf-") as name:
        print(json.dumps(replay(Path(name),editors,args.main,args.lean),indent=2,sort_keys=True))
