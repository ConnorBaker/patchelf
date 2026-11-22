"""Exercise the exact accepted dynamic loader as both an executable and a PT_INTERP."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import resource
import subprocess
import tempfile

parser = argparse.ArgumentParser(description=__doc__)
for name in ("candidate", "selected", "e3ba", "upstream"):
    parser.add_argument(name, type=lambda s: Path(s).resolve())
args = parser.parse_args()
root = Path(__file__).resolve().parent
expected = json.loads((root / "nix-loader.json").read_bytes())
kernel = json.loads((root / "kernel-interpreter.json").read_bytes())
roster = json.load(gzip.open(root / "rpath.json.gz"))["files"]
sha = lambda path: hashlib.sha256(path.read_bytes()).hexdigest()
resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
bash = Path(roster[2]["path"])
source = Path(roster[14]["path"])
for i, file in [(2, bash), (14, source)]:
    assert sha(file) == roster[i]["sha"]
pins = {"candidate":"b1b24e89d20fc2a3c58fb9c2e5e7c324007b43d9907cfbe90e30b7716a21fcc1",
        "selected":"9d860196efbcd414150386a64208036e785db3cc9db26f16c30c239bc9de7981",
        "e3ba":"0643891ecb5debd27a623f38e3878f3bc18a6464dc101f43df263fa10bea692a",
        "upstream":"48efde6a0b19fe6d6f371f770f2a67323b5c656fdb0cc93ea1217b3903ab4261"}
def run(argv):
    p = subprocess.run(argv, capture_output=True, timeout=12,
                       env={k:v for k,v in os.environ.items() if not k.startswith("LD_")})
    return [p.returncode, p.stdout.decode(), p.stderr.decode()]

with tempfile.TemporaryDirectory() as t:
    w = Path(t)
    subjects = {"source": source}
    for name, editor in vars(args).items():
        assert sha(editor) == pins[name]
        dst = w / name
        dst.write_bytes(b"sentinel")
        code, text, err = run([editor, "--force-rpath", "--set-rpath", "$ORIGIN/../lib",
                               "--output", dst, source])
        row = expected[name]
        assert code == row["edit"] and not text and err == row["stderr"]
        assert sha(dst) == row["sha"]
        if not code:
            dst.chmod(0o755)
            subjects[name] = dst
    cmd = ["--noprofile","--norc","-c",'printf "BASH %s\\n" "$BASH_VERSION"; exit 43']
    for name, loader in subjects.items():
        for label, invocation in [("version", ["--version"]), ("verify", ["--verify", bash]), ("actual", [bash, *cmd])]:
            got = run([loader, *invocation])
            want = expected[name]["processes"][label]
            # The glibc version banner contains argv[0], whose basename is stable for each re-run.
            assert got == want, (name, label, got, want)
        target = w / ("bash-" + name)
        assert run([args.upstream, "--set-interpreter", loader, "--output", target, bash])[0] == 0
        assert run([args.upstream, "--print-interpreter", target]) == [0, str(loader)+"\n", ""]
        target.chmod(0o755)
        key = {"source":"original","candidate":"forced","upstream":"cpp"}[name]
        want = kernel[key]
        got = run([target,*cmd])
        assert got == [want["exit"], want["stdout"], want["stderr"]], (key,got)
        print(name, got[0])

    # This operand is already in the loader's string table. Older writers can
    # publish it without ever considering the new growing-pool placement.
    guest = w / "stored-name-guest"
    loader = w / "stored-name-loader"
    assert run([args.upstream, "--set-interpreter", loader, "--output", guest, bash])[0] == 0
    guest.chmod(0o755)
    for mode, flags in [("RPATH", ["--force-rpath"]), ("RUNPATH", [])]:
        for name in ("selected", "e3ba", "candidate"):
            editor = getattr(args, name)
            loader.write_bytes(source.read_bytes())
            loader.chmod(0o755)
            assert run([guest, *cmd]) == [43, kernel["original"]["stdout"], ""]
            assert run([editor, *flags, "--set-rpath", "GLIBC_PRIVATE", "--output", loader, source]) == [0, "", ""]
            assert run([args.upstream, "--print-rpath", loader]) == [0, "GLIBC_PRIVATE\n", ""]
            status, stdout, stderr = run([guest, *cmd])
            assert status == 127 and not stdout and f"info[DT_{mode}] == NULL" in stderr
            print(name, mode, "stored operand", status)
