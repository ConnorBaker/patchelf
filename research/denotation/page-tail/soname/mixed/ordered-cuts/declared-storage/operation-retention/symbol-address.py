"""Compare retaining a named exported value with also retaining its original virtual address."""
import hashlib
import json
from pathlib import Path
import runpy
import struct
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
table = runpy.run_path(str(HERE.parent / "normal-native-d11194a45/suite/width.py"))["table"]


def u64(image, pos):
    return struct.unpack_from("<Q", image, pos)[0]


def make(original, witness):
    image = bytearray(witness)
    sections = u64(image, 40)
    old_sections = u64(original, 40)
    record = lambda i: sections + 64 * i
    old_record = lambda i: old_sections + 64 * i
    got, plt, dyn = (record(i) for i in (6, 7, 8))
    old_got, old_plt, old_dyn = (old_record(i) for i in (6, 7, 8))
    old_pos, old_va = u64(original, old_dyn+24), u64(original, old_dyn+16)
    placed = u64(image, dyn+24)
    assert (placed,old_pos) == (0x188,0x198)
    phdr = next(i for i in range(u64(image,32),u64(image,32)+56*struct.unpack_from("<H",image,56)[0],56)
                if struct.unpack_from("<I",image,i)[0] == 2)
    active = u64(image, phdr+32)
    assert active == 176
    rows = image[placed:placed+active]
    assert rows[-16:] == bytes(16)
    # Restore both original GOT sections, their data and their virtual addresses.
    for i,j in [(got,old_got),(plt,old_plt)]:
        ofs, ln = u64(original,j+24), u64(original,j+32)
        assert u64(image,i+32)==ln
        image[i+16:i+32] = original[j+16:j+32]
        image[ofs:ofs+ln] = original[ofs:ofs+ln]
    struct.pack_into("<QQQ",image,phdr+8,old_pos,old_va,old_va)
    struct.pack_into("<QQQ",image,dyn+16,old_va,old_pos,active+16)
    image[old_pos:old_pos+active] = rows
    # The table is valid at its original base. Named value and original address now differ.
    image[old_pos+active] = original[old_pos+160]
    symbol_table = u64(image,record(3)+24)
    st_value = symbol_table+24+8
    assert u64(image,st_value) == old_va+160 and image[old_pos+160] == 0
    struct.pack_into("<Q",image,st_value,old_va+active)
    return bytes(image)


def probe(path, editor, offset):
    code = """import ctypes, sys
lib=ctypes.CDLL(sys.argv[1])
p=ctypes.c_ubyte.in_dll(lib,'_start')
print(p.value, ctypes.c_ubyte.from_address(ctypes.addressof(p)-int(sys.argv[2])).value,
      ctypes.c_ubyte.in_dll(lib,'sampled').value, ctypes.c_int.in_dll(lib,'package_observation').value)
"""
    named, fixed, sampled, provider = map(int,subprocess.check_output([sys.executable,"-IS","-c",code,path,str(offset)]).split())
    subprocess.run([editor,"validate",path],stdout=subprocess.DEVNULL,check=True)
    info=table(path.read_bytes())
    proc=subprocess.run([path])
    assert (named,sampled,provider,proc.returncode)==(0x85,0,917,53)
    assert info["fits"] and info["declared"]=="85"
    return dict(output=info["sha"],named=named,oldAddress=fixed,sampled=sampled,
                provider=provider,exit=proc.returncode,declared=info["declared"],symbol=info["symbol"],
                needed=subprocess.check_output([editor,"--print-needed",path],text=True).splitlines())


if __name__ == "__main__":
    archive, upstream = map(lambda s: Path(s).resolve(), sys.argv[1:])
    recipe = runpy.run_path(str(HERE / "add-witness/replay.py"))
    assert recipe["h"](upstream.read_bytes()) == recipe["previous"]["upstream_sha"]
    with tempfile.TemporaryDirectory(prefix="patchelf-symbol-") as folder:
        root = Path(folder)
        editor = root / "native"
        with editor.open("wb") as f:
            subprocess.run(["zstd","-qdc",archive],stdout=f,check=True)
        assert recipe["h"](editor.read_bytes()) == recipe["previous"]["tail"]["NATIVE"]["candidate"]
        editor.chmod(0o700)
        recipe["run"](editor,upstream,root)
        pkg = root / "elsewhere"
        (pkg / "lib/withdrawn").rename(pkg / "lib/long-directory-name")
        original = pkg / "bin/source"
        data = (pkg / "bin/witness").read_bytes()
        assert hashlib.sha256(data).hexdigest() == "abb5c56f9e0496502e3afe729377882516e8345fd3646e97476a5d0975ddeb49"
        outputs = {}
        for name, raw, delta in [("move-table",data,0),("move-symbol",make(original.read_bytes(),data),16)]:
            f = pkg / "bin" / name
            f.write_bytes(raw)
            f.chmod(0o755)
            outputs[name] = probe(f,editor,delta)
        assert outputs["move-symbol"]["oldAddress"] == 0 and outputs["move-table"]["oldAddress"] == 133
        print(json.dumps(outputs,indent=2))
