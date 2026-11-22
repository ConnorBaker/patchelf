"""Move the same declared one-byte observer between writable LOAD fields."""
import hashlib
import json
import runpy
import shutil
import struct
import subprocess
import sys
import tempfile
from pathlib import Path

here = Path(__file__).resolve().parent
sections = runpy.run_path(str(here.parents[2] / "reached/replay.py"))["FIX"]["sections"]


def move_observer(data, address, width=1):
    image = bytearray(data)
    table, = struct.unpack_from("<Q", image, 40)
    sec = sections(image)
    index = sec[".bss"][0]
    base = table + 64 * index
    assert struct.unpack_from("<QQQ", image, base + 16) == (128, 128, 1)
    struct.pack_into("<QQQ", image, base + 16, address, address, width)
    symbols = sec[".symtab"][2]
    positions = [
        at for at in range(symbols[4], symbols[4] + symbols[5], symbols[9])
        if image[at + 4] & 15 == 1 and struct.unpack_from("<HQQ", image, at + 6) == (index, 128, 1)
    ]
    at, = positions
    struct.pack_into("<QQ", image, at + 8, address, width)
    return image


def main():
    original, ordinary_offset_output, provider, archive, lean = map(Path, sys.argv[1:])
    results = {}
    with tempfile.TemporaryDirectory(prefix="elf-address-observer-") as scratch:
        work = Path(scratch)
        shutil.copy2(provider, work / "libpkgdep.so")
        editor = work / "patchelf"
        subprocess.run(["zstd", "-dq", archive, "-o", editor], check=True)
        with editor.open("rb") as binary:
            binary_hash = hashlib.file_digest(binary, "sha256").hexdigest()
        assert binary_hash == "7fb2101611fac1942cfc5a2715d1cb8fc41bfbe8a9e496d21b93476fbe758304"
        editor.chmod(0o700)
        for field, address in [("offset", 128), ("virtual_address", 136), ("physical_address", 144)]:
            source = work / "source.so"
            feasible = work / "alternative.so"
            for src, dest in [(original, source), (ordinary_offset_output, feasible)]:
                dest.write_bytes(move_observer(src.read_bytes(), address))
            output = work / "result.so"
            output.write_bytes(b"sentinel")
            stat = output.stat()
            invocation = subprocess.run([editor, "--add-rpath", "x", "--output", output, source], capture_output=True, text=True)
            row = {"address": address, "exit": invocation.returncode, "diagnostic": invocation.stderr.replace(str(work), "$TMP").strip()}
            for key, target in [("source", source), ("feasible", feasible), ("ordinary", output)]:
                if key == "ordinary" and invocation.returncode:
                    row["destination_preserved"] = target.read_bytes() == b"sentinel" and (target.stat().st_mtime_ns, target.stat().st_mode) == (stat.st_mtime_ns, stat.st_mode)
                    continue
                live = subprocess.check_output([sys.executable, "-IS", here / "live.py", target, str(address)], text=True).strip()
                entry = {"sha256": hashlib.sha256(target.read_bytes()).hexdigest(), "provider_watch_wide_header": list(map(int, live.split()))}
                if key != "source":
                    reads = subprocess.check_output([lean, "--run", here / "Observe.lean", source, target], text=True)
                    entry["requested_relocation_and_old_reads"] = reads.splitlines()
                row[key] = entry
            results[field] = row
    verify(results)
    print(json.dumps(results, indent=2))


def verify(results):
    for field, row in results.items():
        assert row["source"]["provider_watch_wide_header"] == [37, 100, 356, 192, 254]
        assert row["feasible"]["provider_watch_wide_header"] == [37, 100, 356, 192, 251]
        reads = row["feasible"]["requested_relocation_and_old_reads"]
        assert reads[0] == "(Except.ok (), Except.ok ())"
        assert sum(line.count("true") for line in reads) == 12
        if field == "offset":
            assert row["exit"] == 0 and row["ordinary"] == row["feasible"]
        else:
            assert row["exit"] == 1 and row["destination_preserved"]
            assert row["diagnostic"] == "patchelf: ADD placements disagree with original package observations"


if __name__ == "__main__":
    main()
