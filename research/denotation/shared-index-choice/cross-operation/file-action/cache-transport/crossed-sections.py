"""Move the note between the symbol table and the enrolled objects' defining section."""
from pathlib import Path
import runpy
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
BOUNDARY = runpy.run_path(str(HERE/"upstream-boundary.py"))
CACHE = BOUNDARY["CACHE"]
from native import digest, fixtures, loader


def reordered(data, reverse):
    directory, rows, names = CACHE["sections"](data)
    note, middle = names.index(b".note.nixos.ldcache"), names.index(b".data")
    owner, table = names.index(b".dynamic"), names.index(b".symtab")
    order = list(range(len(rows)))
    order[note], order[middle] = middle, note
    if reverse:
        order[table], order[owner] = owner, table
    def move(index):
        return order.index(index)
    output = bytearray(data)
    for position, original in enumerate(order):
        record = list(rows[original])
        # All section-index carriers in this fixture. It has no groups or extended symbol indices.
        assert record[1] not in (17, 18)
        record[6] = move(record[6])
        if record[2] & 64 or record[1] in (4, 9):
            record[7] = move(record[7])
        CACHE["lex"].pack_into(output, directory + position * CACHE["lex"].size, *record)
        if record[1] in (2, 11):
            for at in range(record[4], record[4]+record[5], record[9]):
                key, = struct.unpack_from("<H", data, at+6)
                if key < len(rows):
                    struct.pack_into("<H", output, at+6, move(key))
                else:
                    assert key >= 0xff00 and key != 0xffff
    shstr, = struct.unpack_from("<H", data, 62)
    struct.pack_into("<H", output, 62, move(shstr))
    return output


def run(lean):
    repo = Path(subprocess.check_output(["git","-C",HERE,"rev-parse","--show-toplevel"],text=True).strip())
    archive = Path.home() / ".cache/patchelf-research/verified-native" / BOUNDARY["NATIVE_SHA"] / "patchelf.zst"
    with tempfile.TemporaryDirectory(prefix="patchelf-crossed-sections-") as temp:
        root = Path(temp)
        native = root/"native"
        subprocess.run(["zstd","-dq",archive,"-o",native],check=True)
        native.chmod(0o700)
        assert digest(native.read_bytes()) == BOUNDARY["NATIVE_SHA"]
        fixtures(repo,root)
        cached = root/"cached"
        subprocess.run([native,"--build-resolution-cache","--output",cached,root/"watch"],check=True)
        for reverse in (False,True):
            src, out = root/"source", root/"result"
            original = reordered(cached.read_bytes(),reverse)
            src.write_bytes(original)
            loader(src)
            note, table, objects = CACHE["observe"](src)
            owner = objects[1][1]
            assert (note, table, owner) == ((22,20,25) if reverse else (22,25,20))
            cmd = [lean,"--run",HERE.parent/"FileRun.lean",f"{table}:50","--",
                   "--replace-needed","libboth.so","libboth.so:x",
                   "--replace-needed","libother.so","libother.so:x","--output",out,src]
            subprocess.run([native,"validate",src],check=True,capture_output=True)
            out.write_bytes(b"sentinel")
            edit = subprocess.run(cmd,text=True,capture_output=True)
            assert edit.returncode == 0 and not edit.stdout and not edit.stderr, edit
            after, new_table, new_objects = CACHE["observe"](out)
            assert after is None and new_table == table - int(table > note)
            assert new_objects[1][1] == owner - int(owner > note)
            assert [obj[-1] for obj in new_objects] == [200,200]
            assert BOUNDARY["first_needed"](out.read_bytes()) == (b"libboth.so:x",b"libother.so:x")
            assert src.read_bytes() == original
            subprocess.run([native,"validate",out],check=True,capture_output=True)
            loader(out)
            print(table, owner, new_table, new_objects[1][1], digest(original), digest(out.read_bytes()))


if __name__ == "__main__":
    run(sys.argv[1])
