"""Compare public removal with a per-role stable row filter on the recorded i386 fixture."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess
import tempfile

parser = argparse.ArgumentParser(description=__doc__)
for arg in ("world", "editor", "qemu", "sysroot"):
    parser.add_argument(arg, type=Path)
parser.add_argument("--compare-only", action="store_true", help="Observe an independent editor without requiring the same file layout")
args = parser.parse_args()
sha = lambda data: hashlib.sha256(data).hexdigest()
with tempfile.TemporaryDirectory() as temporary:
    work = Path(temporary)
    for name in ("a", "b"):
        shutil.copytree(args.world / name, work / name)
    source = work / "source"
    shutil.copy2(args.world / "aa", source)
    raw = source.read_bytes()
    assert sha(raw) == "69f8cd1e0d751499e3cdd9e363308adc99ea373be68cf1530b1a10b597f67736"
    filtered = bytearray(raw)
    names = []
    for table, pool in ((0x3f54, 0x1000), (0x6f54, 0x5000)):
        rows = list(struct.iter_unpack("<II", raw[table:table + 160]))
        stop = next(i for i, (tag, _) in enumerate(rows) if tag == 0)
        active = rows[:stop]
        index, = [value for tag, value in active if tag == 1]
        names.append(raw[pool+index:raw.index(0, pool+index)].decode())
        kept = [row for row in active if row[0] not in (15, 29)]
        assert len(kept) + 1 == len(active)
        for i, row in enumerate([*kept, rows[stop]]):
            struct.pack_into("<II", filtered, table + 8*i, *row)
    assert names == ["libchoice.so", "libsecond.so"]
    witness = work / "witness"
    witness.write_bytes(filtered)
    witness.chmod(0o755)
    def observe(file):
        statuses = []
        for directory in (None, "a", "b"):
            flags = [] if directory is None else ["-E", "LD_LIBRARY_PATH="+str(work/directory)]
            proc = subprocess.run([args.qemu, "-L", args.sysroot, *flags, file],
                                  capture_output=True, env={"PATH": os.defpath}, timeout=20)
            statuses.append(proc.returncode)
        return statuses
    def emitted_paths(data):
        views = []
        for table, pool in ((0x3f54, 0x1000), (0x6f54, 0x5000)):
            paths = []
            for tag, index in struct.iter_unpack("<II", data[table:table + 160]):
                if tag == 0:
                    break
                if tag in (15, 29):
                    paths.append([tag, data[pool+index:data.index(0,pool+index)].decode()])
            views.append(paths)
        return views
    records = []
    for file in (source, witness):
        dest = work / "dest"
        dest.write_bytes(b"sentinel")
        dest.chmod(0o755)
        proc = subprocess.run([args.editor, "--remove-rpath", "--output", dest, file], capture_output=True)
        data = dest.read_bytes()
        if not args.compare_only:
            assert data == (b"sentinel" if proc.returncode else filtered)
        records.append(dict(input=sha(file.read_bytes()), guest=observe(file),
                            path=subprocess.check_output([args.editor,"--print-rpath",file]).decode().strip(),
                            linked_needed=subprocess.check_output([args.editor,"--print-needed",file]).decode().strip(),
                            status=proc.returncode, error=proc.stderr.decode().strip(),output=sha(data),
                            emitted_guest=None if proc.returncode else observe(dest),
                            emitted_paths=None if proc.returncode else emitted_paths(data)))
    assert records[1]["guest"] == [127,88,35]
    assert records[0]["guest"][0] == 88 and source.read_bytes() == raw
    print(json.dumps(dict(editor=sha(args.editor.read_bytes()), names=names, cases=records),indent=2))
