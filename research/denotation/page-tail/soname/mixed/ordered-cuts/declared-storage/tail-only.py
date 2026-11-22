"""Check declared objects across and strictly after the active DYNAMIC table."""
import argparse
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
TEMPLATE = "03b09da906d44a3eadba7d2dd90a16b68e1f7c63"
NATIVE = {"selected": "9d860196efbcd414150386a64208036e785db3cc9db26f16c30c239bc9de7981",
          "candidate": "301d185fffaee3da2342a61c22d9dbd75d58fe49202905b8cafa1931538ae3b8"}
REQUEST = "$ORIGIN/../lib/long-directory-name"


def digest(b):
    return hashlib.sha256(b).hexdigest()


def loaded(path, width):
    script = ('import ctypes,sys; lib=ctypes.CDLL(sys.argv[1]); '
              'print(bytes((ctypes.c_ubyte*int(sys.argv[2])).in_dll(lib,"_start")).hex(),'
              'ctypes.c_ubyte.in_dll(lib,"sampled").value)')
    return subprocess.check_output([sys.executable, "-IS", "-c", script, path, str(width)], text=True).split()


def run(work, editors):
    for filename in ("grow.py", "probe.s", "dynamic.ld"):
        (work/filename).write_bytes(subprocess.check_output(
            ["git", "-C", HERE, "show", TEMPLATE + ":lean/tests/fixtures/page-tail/" + filename]))
    data, _ = runpy.run_path(str(work/"grow.py"))["build"](work, "/original/long", "libsample.so")
    assert digest(data) == "0b0cbd82fc88067c8a5f9d53eb74153c625bff280cd46d20e9c779c8170d0ac0"
    table = runpy.run_path(str(HERE/"normal-native-d11194a45/suite/width.py"))["table"]
    # Last byte before the active end, first byte after it, and the declared end.
    expected = [(159, 1, 160), (159, 2, 176), (160, 1, 176),
                (176, 17, 208), (239, 1, 240), (239, 2, None)]
    cases = []
    for start, width, required_size in expected:
        image = bytearray(data)
        image[268] = 17
        struct.pack_into("<HQQ", image, 270, 8, 0x400198 + start, width)
        for j in range(max(start,160), min(240,start+width)):
            image[0x198+j] = (j % 31) + 128
        src = work/"source"
        src.write_bytes(image)
        src.chmod(0o755)
        declared = table(image)
        assert declared["symbol"] == [8,start,width] and declared["section"] == [0x198,240]
        source_loaded = loaded(src,width)
        assert source_loaded[0] == declared["declared"] and source_loaded[1] == "0"
        assert subprocess.run([src]).returncode == 53
        record = {"start":start, "width":width, "source":digest(image), "sourceLoaded":source_loaded}
        for name, editor in editors.items():
            dest = work/"result"
            cmd = subprocess.run([editor,"--set-rpath",REQUEST,"--output",dest,src],capture_output=True,text=True)
            result = {"status":cmd.returncode, "stderr":cmd.stderr.strip()}
            succeeds = required_size is not None and (name == "candidate" or required_size == 160)
            assert cmd.returncode == (0 if succeeds else 1), (start, width, name, result)
            if cmd.returncode:
                assert not dest.exists()
            else:
                info = table(dest.read_bytes())
                result.update(output=info["sha"], section=info["section"], program=info["program"],
                              pathPositions=[i for i,r in enumerate(info["sectionRows"]) if r[0]==29],
                              loaded=loaded(dest,width), startup=subprocess.run([dest]).returncode)
                assert info["fits"] and info["symbol"] == declared["symbol"]
                assert info["declared"] == declared["declared"]
                assert info["section"][1] == required_size and info["program"][1] == 160
                assert info["programRows"] == info["sectionRows"] and result["pathPositions"] == [2]
                assert result["loaded"] == source_loaded and result["startup"] == 53
                assert subprocess.check_output([editor,"--print-rpath",dest],text=True).rstrip("\n") == REQUEST
                subprocess.run([editor,"validate",dest],check=True,stdout=subprocess.DEVNULL)
                dest.unlink()
            record[name] = result
        assert src.read_bytes() == image
        cases.append(record)
    return cases


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive_directory", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="patchelf-tail-object-") as folder:
        work = Path(folder)
        editors = {}
        for name, sha in NATIVE.items():
            editor = work/name
            with editor.open("wb") as out:
                subprocess.run(["zstd","-qdc",args.archive_directory/sha/"patchelf.zst"],stdout=out,check=True)
            assert digest(editor.read_bytes()) == sha
            editor.chmod(0o700)
            editors[name] = editor
        print(json.dumps({"native":NATIVE,"request":REQUEST,"cases":run(work,editors)},indent=2))
