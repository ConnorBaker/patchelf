"""Exercise the prepared qualifier and actual archived command on the same generated input."""
import concurrent.futures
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
REQUEST = "$ORIGIN/../lib/long-directory-name"


def sha(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()


def fixtures(dest):
    runpy.run_path(str(HERE.parent / "cases.py"))["make"](dest)
    for start, size in [(159, 1), (159, 2), (160, 1), (176, 17), (239, 1), (239, 2)]:
        data = bytearray((dest / "width96").read_bytes())
        struct.pack_into("<HQQ", data, 270, 8, 0x400198 + start, size)
        for j in range(max(start, 160), min(240, start + size)):
            data[0x198 + j] = (j % 31) + 128
        (dest / f"tail-{start}-{size}").write_bytes(data)
    for name, offset, value in [("zero-hole", 2048, 0), ("sampled-func", 292, 18), ("zero-sized-sampled", 304, 0)]:
        data = bytearray((dest / "width96").read_bytes())
        data[offset] = value
        (dest / name).write_bytes(data)
    for size in [43, 45]:
        data = bytearray((dest / "tail-176-17").read_bytes())
        struct.pack_into("<Q", data, 0x198 + 7 * 16 + 8, size)
        (dest / f"strsz{size}").write_bytes(data)
    data = bytearray((dest / "width41").read_bytes())
    struct.pack_into("<H", data, 60, 12)
    struct.pack_into("<IIQQQQIIQQ", data, 720 + 64 * 11, 0, 1, 0, 0, 0x198 + 160, 1, 0, 0, 1, 0)
    (dest / "late-backed").write_bytes(data)


def run(sdk, tiers, work):
    files = work / "cases"
    files.mkdir()
    fixtures(files)
    stage = next(p for p in tiers if (p / "PreparedCase.lean").is_file())
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(str(p) for p in tiers))
    receipt = json.loads((HERE.parent / "normal-native-d11194a45/archive-check.json").read_bytes())
    archive = Path(receipt["path"])
    assert sha(archive) == receipt["compressedSHA"]
    native = work / "patchelf"
    with native.open("wb") as out:
        subprocess.run(["zstd", "-dc", archive], stdout=out, check=True)
    assert sha(native) == receipt["decompressedSHA"]
    native.chmod(0o700)
    table = runpy.run_path(str(HERE.parent / "normal-native-d11194a45/suite/width.py"))["table"]
    def process(*args):
        return subprocess.run(args, env=env, cwd=stage, text=True, capture_output=True, timeout=90)
    cases = ["width40", "width41", "width96", "width121", "first", "last", "two", "equal",
             "peer-null", "peer-null-mark", "peer-nobits", "peer-progbits", "zero-hole", "sampled-func",
             "zero-sized-sampled", "strsz43", "strsz45", "late-backed"] + sorted(p.name for p in files.glob("tail-*"))
    def check(name):
        src, out, target = files / name, work / (name + ".prepared"), work / (name + ".native")
        src.chmod(0o700)
        actual = process(native, "--set-rpath", REQUEST, "--output", target, src)
        verdict = process(sdk / "lean", "-DwarningAsError=true", "--run", stage / "PreparedCase.lean", src, REQUEST, out)
        assert (out.exists(), target.exists()) == (verdict.returncode == 0, actual.returncode == 0)
        result = {"source":sha(src), "qualifier":(verdict.stdout + verdict.stderr).strip(),
                  "sourceValid":process(native, "validate", src).returncode == 0,
                  "command":actual.returncode, "diagnostic":actual.stderr.strip()}
        if out.exists():
            assert target.exists() and out.read_bytes() == target.read_bytes(), name
        if target.exists():
            info = table(target.read_bytes())
            srcinfo = table(src.read_bytes())
            target.chmod(0o700)
            result.update(output=sha(target), prepared=out.exists(), outputValid=process(native, "validate", target).returncode==0,
                          cut=[i for i, r in enumerate(info["sectionRows"]) if r[0]==29], activeRows=len(info["sectionRows"]),
                          declaredSize=info["section"][1], segmentSize=info["program"][1],
                          declaredObjectEqual=info["declared"]==srcinfo["declared"],
                          startup=[process(src).returncode, process(target).returncode])
        return name, result
    with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
        result = dict(pool.map(check, cases))
    diagnose = process(sdk/"lean","-DwarningAsError=true","--run", HERE/"StageCheck.lean",
                       files/"peer-null-mark",files/"late-backed")
    assert diagnose.returncode == 0, diagnose.stderr
    return {"request":REQUEST, "native":sha(native), "cases":result,
            "stage":diagnose.stdout.strip().replace(str(files) + "/", "").splitlines()}


if __name__ == "__main__":
    sdk, *tiers = [Path(p).resolve() for p in sys.argv[1:]]
    with tempfile.TemporaryDirectory(prefix="extended-storage-cases-") as tmp:
        print(json.dumps(run(sdk, tiers, Path(tmp)), indent=2))
