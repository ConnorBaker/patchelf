"""Run the ordinary predecessor and candidate on one object spanning two program-header fields."""
import hashlib
import json
import os
import runpy
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
move = runpy.run_path(str(HERE / "address-observer.py"))["move_observer"]


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main(lean, run, baseline, candidate, original, offset_output, provider):
    results = {}
    with tempfile.TemporaryDirectory(prefix="elf-cross-field-") as scratch:
        work = Path(scratch)
        shutil.copy2(provider, work / "libpkgdep.so")
        for width in (1, 2, 3):
            address = 135
            source = work / "source.so"
            source.write_bytes(move(original.read_bytes(), address, width))
            prior = subprocess.check_output([sys.executable, "-IS", HERE / "live.py", source, str(address)], text=True)
            assert prior.strip() == "37 100 356 0 192"
            case = {"width": width, "source": digest(source), "source_live": prior.strip(), "outcomes": {}}
            for name, lib in (("offset_only", baseline), ("five_fields", candidate)):
                env = dict(os.environ, LEAN_PATH=str(lib))
                dest = work / "out.so"
                dest.write_bytes(b"sentinel")
                dest.chmod(0o640)
                stat = dest.stat()
                proc = subprocess.run([lean, "--run", run, "--add-rpath", "x", "--output", dest, source], env=env, text=True, capture_output=True)
                outcome = {"exit": proc.returncode, "stdout": proc.stdout.strip(), "diagnostic": proc.stderr.strip().replace(str(work), "$TMP")}
                if proc.returncode:
                    assert dest.read_bytes() == b"sentinel" and (dest.stat().st_mode, dest.stat().st_mtime_ns) == (stat.st_mode, stat.st_mtime_ns)
                    outcome["untouched"] = True
                else:
                    live = subprocess.check_output([sys.executable, "-IS", HERE / "live.py", dest, str(address)], text=True).strip()
                    roots = subprocess.check_output([lean, "--run", HERE / "normal-native-6ea77debd/Roots.lean", f"{source}={dest}"], env=env, text=True)
                    outcome.update(output=digest(dest), live=live, readback=roots.replace(str(work), "$TMP").strip())
                    assert dest.read_bytes()[address:address+width] == source.read_bytes()[address:address+width]
                    assert live.split()[:3] == ["37", "100", "356"]
                    assert roots.count("true") == 33
                    if width == 2:
                        assert dest.read_bytes() == move(offset_output.read_bytes(), address, width)
                case["outcomes"][name] = outcome
            expected = {1: (0, 0), 2: (1, 0), 3: (1, 1)}[width]
            assert tuple(entry["exit"] for entry in case["outcomes"].values()) == expected
            if width == 1:
                assert case["outcomes"]["offset_only"]["output"] == case["outcomes"]["five_fields"]["output"]
            results[str(width)] = case
    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    main(*map(Path, sys.argv[1:]))
