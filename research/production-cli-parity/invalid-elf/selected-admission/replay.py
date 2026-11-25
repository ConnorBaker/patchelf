"""Compare public file admission on the upstream fixtures and a running private-library client."""
import argparse
import hashlib
import io
import json
import os
from pathlib import Path
import subprocess
import sys
import tarfile
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
UPSTREAM = "2b4b49d36b62690860414dd127f567be4f1f3208"
SELECTED = "9b821eb7745a95e4d90eab96832c42ed20ed2a608b0fd9dbe5dbd0c3266a880f"
SENTINEL = b"previous destination"
ENV = dict(os.environ)
for key in ("LD_LIBRARY_PATH", "LD_PRELOAD", "PATCHELF_DEBUG"):
    ENV.pop(key, None)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def run(args, **kwargs):
    return subprocess.run(args, env=ENV, check=True, **kwargs)


def compare(lean, work):
    assert digest(lean.read_bytes()) == SELECTED
    members = ["src", "tests/invalid-elf.sh", "tests/invalid-elf", "tests/no-rpath-prebuild/no-rpath-amd64"]
    data = run(["git", "archive", UPSTREAM, *members], cwd=ROOT, capture_output=True).stdout
    with tarfile.open(fileobj=io.BytesIO(data)) as archive:
        archive.extractall(work, filter="data")
    cpp = work/"cpp"
    run(["c++", "-std=c++17", "-O2", "src/patchelf.cc", "-o", cpp], cwd=work)
    script, cases = work/"tests/invalid-elf.sh", work/"cases.json"
    run([sys.executable, HERE.parent/"replay.py", "--upstream", script, "--c", cpp, "--prior", lean,
         "--current", lean, "--result", cases], cwd=work)
    facts = json.loads(cases.read_bytes())
    official = {}
    for name, case in facts["cases"].items():
        assert case["prior"] == case["current"]
        row = {"original": case["source"], "args": case["argv"], "pattern": case["pattern"]}
        for role, key in (("lean", "current"), ("cpp", "c")):
            literal, dest = (case[key][k] for k in ("literal", "sentinel"))
            row[role] = dict(exit=literal["exit"], printed=literal["stdout"], stderr=literal["stderr"],
                             passes=literal["script_ok"], wrote=dest["published"], output=dest["output"])
            assert literal["exit"] == dest["exit"] and literal["stdout"] == dest["stdout"]
        assert row["cpp"]["passes"]
        official[name] = row

    pkg = work/"moved"
    pkg.mkdir()
    run(["cc", "-shared", "-fPIC", "-Wl,-soname,libprivate.so", "-x", "c", "-", "-o", pkg/"libprivate.so"],
        input=b"int private_value(void) { return 73; }\n")
    original = pkg/"linked"
    run(["cc", "-Wl,-z,noexecstack", "-x", "c", "-", "-x", "none", "-L"+str(pkg), "-lprivate",
         "-Wl,-rpath,$ORIGIN", "-o", original],
        input=b"extern int private_value(void); int main(void) { return private_value(); }\n")
    raw = original.read_bytes()
    assert raw[:6] == b'\x7fELF\x02\x01'
    sectionless = bytearray(raw)
    sectionless[40:48] = bytes(8)
    sectionless[58:64] = bytes(6)
    wrong_index = raw[:62] + raw[60:62] + raw[64:]  # First ordinary index beyond this table.
    # The companion has a real section-name table and no file-backed named DYNAMIC.
    debug = pkg/"linked.debug"
    run(["objcopy", "--only-keep-debug", original, debug])
    split_debug = {}
    for role, tool in (("cpp", cpp), ("lean", lean)):
        shown = run([tool, "--print-os-abi", "--print-rpath", debug], capture_output=True)
        assert shown.stdout == b"System V\n"
        split_debug[role] = {"exit": shown.returncode, "stdout": shown.stdout.decode(), "stderr": shown.stderr.decode()}
    dst = pkg/"out"
    actions = {"copy": [], "stack": ["--print-execstack"], "abi then named path": ["--print-os-abi", "--print-rpath"],
               "set ABI in place": ["--set-os-abi", "GNU"]}
    controls = {}
    for shape, source in (("original", raw), ("absent sections", bytes(sectionless)), ("index outside", wrong_index)):
        src = pkg/"input"
        record = controls[shape] = {"original": digest(source), "actions": {}}
        for label, args in actions.items():
            action = record["actions"][label] = {}
            for role, cmd in (("lean", lean), ("cpp", cpp)):
                src.write_bytes(source)
                src.chmod(0o755)
                assert subprocess.run([src], env=ENV).returncode == 73
                dst.write_bytes(SENTINEL)
                dst.chmod(0o755)
                inplace = label == "set ABI in place"
                cli = subprocess.run([cmd, *args, *([] if inplace else ["--output", dst]), src],
                                     capture_output=True, env=ENV)
                out = (src if inplace else dst).read_bytes()
                expected = source[:7]+bytes([3])+source[8:] if inplace else source
                if cli.returncode == 0:
                    assert out == expected
                    assert subprocess.run([src if inplace else dst], env=ENV).returncode == 73
                else:
                    assert out == (source if inplace else SENTINEL)
                action[role] = dict(exit=cli.returncode, stdout=cli.stdout.decode(), stderr=cli.stderr.decode().strip(),
                                    bytes=digest(out), ran=(73 if cli.returncode == 0 else None))
        if shape != "original":
            assert all(a["cpp"]["exit"] == 1 for a in record["actions"].values())
            assert record["actions"]["abi then named path"]["lean"]["stdout"] == "System V\n"
            for name in ("copy", "stack", "set ABI in place"):
                assert record["actions"][name]["lean"]["ran"] == 73
    runlib = pkg/"libprivate.so"
    runlib.rename(pkg/"withdrawn")
    assert subprocess.run([original], env=ENV, stderr=subprocess.DEVNULL).returncode == 127
    return dict(split_debug=split_debug, withdrawn_provider=127, upstream=UPSTREAM, cpp=digest(cpp.read_bytes()), selected=SELECTED,
                official_script=facts["script"], cases=official, controls=controls)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--editor", type=Path, default=ROOT/"editor/.lake/build/bin/patchelf")
    args = p.parse_args()
    with TemporaryDirectory(prefix="patchelf-admission-") as tmp:
        print(json.dumps(compare(args.editor.resolve(), Path(tmp)), indent=2))
