"""Re-elect subscribed values when the program table moves to different file storage."""
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from native import fixtures, loader, digest
from upstream import watched


def move_table(src):
    data = bytearray(src)
    table, = struct.unpack_from("<Q", data, 32)
    width, count = struct.unpack_from("<HH", data, 54)
    assert (table, width, count) == (64, 56, 9)
    dest = 8192
    size = count * width
    assert not any(data[dest:dest + size])
    data[dest:dest + size] = data[table:table + size]
    struct.pack_into("<Q", data, 32, dest)
    assert struct.unpack_from("<I", data, dest)[0] == 6
    struct.pack_into("<QQQ", data, dest + 8, dest, dest, dest)
    first_load = dest + 2 * width
    assert struct.unpack_from("<I", data, first_load)[0] == 1
    struct.pack_into("<QQ", data, first_load + 32, dest + size, dest + size)
    return data


def check(lean):
    repo = Path(subprocess.check_output(
        ["git", "-C", HERE, "rev-parse", "--show-toplevel"], text=True).strip())
    with tempfile.TemporaryDirectory(prefix="patchelf-moved-program-table-") as tmp:
        root = Path(tmp)
        fixtures(repo, root)
        src, dst = root / "watch", root / "moved"
        dst.write_bytes(move_table(src.read_bytes()))
        assert watched(src) == watched(dst)
        loader(src)
        loader(dst)
        print(digest(src.read_bytes()), digest(dst.read_bytes()), flush=True)
        subprocess.run([lean, "--run", HERE / "OriginReading.lean", src, dst], check=True)


if __name__ == "__main__":
    check(sys.argv[1])
