"""Use the predecessor verifier with the factored source catalogue."""
import gzip
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

packet = Path(__file__).resolve().parent.parent
parent = packet.parent
read = lambda f: json.loads(gzip.decompress(f.read_bytes()))
new = read(packet / "verification/sources.json.gz")
old = read(parent / "verification/sources.json.gz")
old_text = read(parent / "verification/unchanged-source.json.gz")
with tempfile.TemporaryDirectory() as tmp:
    copy = Path(tmp)
    verify = copy / "verification"
    verify.mkdir()
    bundled = {}
    for n, row in new.items():
        if row["category"] != "research":
            continue
        if "parent" in row:
            prev = old[n]
            if "file" in prev:
                bundled[n] = (parent / prev["file"]).read_text()
            else:
                bundled[n] = old_text[n]
        else:
            dst = copy / row["file"]
            dst.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(packet / row["file"], dst)
    shutil.copyfile(packet / "verification/sources.json.gz", verify / "sources.json.gz")
    shutil.copyfile(packet / "verification/costs.json", verify / "costs.json")
    (verify / "unchanged-source.json.gz").write_bytes(gzip.compress(json.dumps(bundled).encode()))
    original_script = parent / "verification/replay.py"
    shutil.copyfile(original_script, verify / "replay.py")
    # The SDK kernel checker scans regular object files in the replay prefix.
    subprocess.run([sys.executable, verify / "replay.py", *sys.argv[1:],
                    "--rebuild", "D18FittingRun"], check=True)
