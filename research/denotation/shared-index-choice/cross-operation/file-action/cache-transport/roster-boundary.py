"""An unrequested ELF64 object genuinely above 4 GiB distinguishes two subscription domains."""
import argparse
from pathlib import Path
import runpy
import struct
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CTL = runpy.run_path(str(HERE/"controls.py"))
COMMON = CTL["COMMON"]
from native import fixtures, digest, loader


def high_owner(cached):
    data = CTL["note_owner"](cached)
    directory, rows, labels = COMMON["sections"](data)
    note = labels.index(b".note.nixos.ldcache")
    table = labels.index(b".symtab")
    def raise_address(at):
        value, = struct.unpack_from("<Q", data, at)
        struct.pack_into("<Q", data, at, value + 2**32)
    raise_address(directory + 64*note + 16)
    raise_address(rows[table][4] + 47*rows[table][9] + 8)
    phoff, = struct.unpack_from("<Q",data,32)
    width, count = struct.unpack_from("<HH",data,54)
    roles = []
    for i in range(count):
        at = phoff + i*width
        kind, _, offset = struct.unpack_from("<IIQ",data,at)
        if kind in (1,4) and offset == rows[note][4]:
            raise_address(at+16)
            raise_address(at+24)
            roles.append(kind)
    assert sorted(roles) == [1,4]
    return data


def read50(data):
    _, rows, labels = COMMON["sections"](data)
    tab = rows[labels.index(b".symtab")]
    name, info, _, owner, address, length = struct.unpack_from("<IBBHQQ",data,tab[4]+50*tab[9])
    pool = rows[tab[6]][4]
    assert data[pool+name:data.index(0,pool+name)] == COMMON["names"][1] and info==1 and length==1
    section = rows[owner]
    assert labels[owner] == b".dynamic" and section[3] <= address < section[3]+section[5]
    return data[section[4]+address-section[3]]


def check(lean, accepts):
    repo = Path(subprocess.check_output(["git","-C",HERE,"rev-parse","--show-toplevel"],text=True).strip())
    archive = Path.home()/".cache/patchelf-research/verified-native"/CTL["SHA"]/"patchelf.zst"
    with tempfile.TemporaryDirectory(prefix="patchelf-roster-boundary-") as tmp:
        root = Path(tmp)
        native = root/"native"
        subprocess.run(["zstd","-dq",archive,"-o",native],check=True)
        native.chmod(0o700)
        assert digest(native.read_bytes()) == CTL["SHA"]
        fixtures(repo,root)
        cached = root/"cached"
        subprocess.run([native,"--build-resolution-cache","--output",cached,root/"watch"],check=True)
        src = root/"high"
        before = high_owner(cached)
        src.write_bytes(before)
        assert read50(before) == 200
        subprocess.run([native,"validate",src],capture_output=True,check=True)
        loader(src)
        for label, ids, wanted in [("plain",[],224),("row50",["25:50"],200 if accepts else None)]:
            dst = root/"published"
            dst.write_bytes(b"untouched")
            run = subprocess.run([lean,"--run",HERE.parent/"FileRun.lean",*ids,"--",*CTL["REPLACE"],
                                  "--output",dst,src],capture_output=True,text=True)
            out = dst.read_bytes()
            assert src.read_bytes() == before
            if wanted is None:
                assert run.returncode==1 and out==b"untouched" and "object extends beyond its declared section" in run.stderr
            else:
                assert run.returncode==0 and not run.stderr and read50(out)==wanted, run
                subprocess.run([native,"validate",dst],capture_output=True,check=True)
                loader(dst)
            print(" ".join(filter(None,[label,digest(before),str(run.returncode),digest(out),run.stderr.strip()])))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("lean",type=Path)
    parser.add_argument("--selective",action="store_true",help="expect the selective reader to admit row 50")
    args = parser.parse_args()
    check(args.lean,args.selective)
