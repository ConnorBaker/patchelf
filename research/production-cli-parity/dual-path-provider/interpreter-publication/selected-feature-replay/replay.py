"""Replay pinned command fixtures using archived editors. No compilation or guest required."""
import argparse
import gzip
import hashlib
import importlib.util
import io
import json
import os
import shlex
from pathlib import Path
import subprocess
import sys
import tarfile
import tempfile

CANDIDATE = "027bebb8545be85dd5e7c0b4a9b3732ae0ca28e6"
GROUP = "b7fcc6ba2797d49f59db3f62d3825aee1f4a3f15"
LOCATION = "research/production-cli-parity/upstream-skips/selected-ea8d81e4a/elf32-add-needed/ordered-add/registered-batch/native-ceeccc32"
EDITORS = {"229": "4bfddbe6f620318f04052fc0426a69881fab98e1e172eae84e767f5148a421ab",
           "298": "31a06eaba9c809edcdd3d1b6ccae825c9aaf3f2d1a565a1944451e56535dbcf1",
           "027": "24c5d45c323c4708c37ae4f0d29211352d25c00e5406c436d95a7b0a8ee3e768"}


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def tracked(spec):
    return subprocess.check_output(["git", "show", spec])


def proxy(args):
    output = Path(args[args.index("--output") + 1])
    source = Path(args[-1])
    # Case 70 places --output before the input too.
    original, existed = digest(source), output.is_file()
    result = subprocess.run([os.environ["NATIVE_EDITOR"], *args], capture_output=True)
    record = dict(argv=args[:args.index("--output")], input=original, existing=existed,
                  target=output.name, status=result.returncode, stdout=result.stdout.hex(),
                  stderr=result.stderr.hex(), after=digest(output) if output.is_file() else None)
    assert digest(source) == original
    with open(os.environ["EDIT_LOG"], "a") as stream:
        print(json.dumps(record), file=stream)
    sys.stdout.buffer.write(result.stdout)
    sys.stderr.buffer.write(result.stderr)
    return result.returncode


def replay(root, cache):
    fixtures = root/"fixtures"
    fixtures.mkdir()
    names = ("add-needed-anchor.py", "edit-needed-anchor.py", "replace-needed-indices.py",
             "elf32_roles.py", "add-needed-anchor.elf.gz", "add-needed-anchor-stripped.elf.gz",
             "needed-common-index.elf.gz")
    for name in names:
        (fixtures/name).write_bytes(tracked(f"{CANDIDATE}:lean/tests/fixtures/{name}"))
    sys.path.insert(0, str(fixtures))
    spec = importlib.util.spec_from_file_location("anchor", fixtures/names[0])
    anchor = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(anchor)
    wrapper = root/"editor"
    wrapper.write_text("#!/bin/sh\nexec " + shlex.join([sys.executable, str(Path(__file__).resolve()), "--proxy"]) + ' "$@"\n')
    wrapper.chmod(0o755)
    expected = json.loads(tracked(f"{GROUP}:{LOCATION}/grouped-candidate.json"))
    bundle = tarfile.open(fileobj=io.BytesIO(tracked(f"{GROUP}:{LOCATION}/grouped-inputs.tar.gz")))
    report = {}
    for key, sha in EDITORS.items():
        exe = root/("editor-"+key)
        with exe.open("wb") as out:
            subprocess.run(["zstd", "-dq", "-c", cache/sha/"patchelf.zst"], stdout=out, check=True)
        assert digest(exe) == sha
        exe.chmod(0o755)
        data = report[key] = {"sha256": sha, "groups": [], "normal": {}}
        for case in expected:
            name = case["fixture"]
            src, dest = root/name, root/"group-dst"
            src.write_bytes(bundle.extractfile("data/"+name).read())
            dest.unlink(missing_ok=True)
            assert digest(src) == case["source_sha256"]
            process = subprocess.run([exe, *case["argv"], "--output", dest, src], capture_output=True)
            assert (process.returncode, process.stdout.decode(), process.stderr.decode()) == (case["status"], case["stdout"], case["stderr"])
            assert digest(src) == case["source_sha256"] and digest(dest) == case["sha256"]
            assert dest.read_bytes() == bundle.extractfile("out/"+name+"-"+case["case"]).read()
            runtime, fixed = anchor.observe(dest.read_bytes(), anchor.compiled_address(src.read_bytes()))
            assert runtime == fixed == [x.encode() for x in case["expected"]]
            data["groups"].append([name, case["case"], digest(src), digest(dest), case["expected"]])
        for number, script in zip([70, 71, 72], names[:3]):
            log = root/"commands"
            log.unlink(missing_ok=True)
            env = dict(os.environ, EDIT_LOG=str(log), NATIVE_EDITOR=str(exe), PATCHELF_BIN=str(wrapper), PYTHONDONTWRITEBYTECODE="1")
            res = subprocess.run([sys.executable, fixtures/script], capture_output=True, env=env)
            rows = [json.loads(x) for x in log.read_text().splitlines()]
            data["normal"][number] = dict(status=res.returncode, commands=rows)
            assert res.returncode == int(number == 72 and key == "229"), (key, number, res.stderr)
        raw, client = root/"raw", root/"original"
        raw.write_bytes(bytes([255, 110]))
        client.write_bytes(gzip.decompress((fixtures/"add-needed-anchor.elf.gz").read_bytes()))
        data["counted"] = {}
        baseline = json.loads(tracked(f"925cd97d5e0362de1a9201ccf620cebde81f457e:{LOCATION.replace('native-ceeccc32', 'native-298e41ad')}/counted-add.json"))["commands"]
        for label in ("counted-one", "counted-pair", "counted-repeat"):
            src = root/"counted-one" if label == "counted-repeat" else client
            dst = root/label
            dst.unlink(missing_ok=True)
            args = ["--add-needed", "@"+str(raw)]
            if label == "counted-pair":
                args.extend(["--add-needed", "libfoo.so"])
            run = subprocess.run([exe, *args, "--output", dst, src], capture_output=True)
            data["counted"][label] = dict(source=digest(src), output=digest(dst), status=run.returncode,
                                           stdout=run.stdout.hex(), stderr=run.stderr.hex())
            assert data["counted"][label] == baseline[label]
        exe.unlink()
    for number in (70, 71, 72):
        assert report["298"]["normal"][number] == report["027"]["normal"][number]
        if number < 72:
            assert report["229"]["normal"][number] == report["027"]["normal"][number]
    return report


if __name__ == "__main__":
    if sys.argv[1:2] == ["--proxy"]:
        raise SystemExit(proxy(sys.argv[2:]))
    parser = argparse.ArgumentParser()
    parser.add_argument("cache", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as temp:
        rows = replay(Path(temp), args.cache)
    args.output.write_bytes(gzip.compress(json.dumps(rows, sort_keys=True).encode(), mtime=0))
