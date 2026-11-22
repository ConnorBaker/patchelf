from pathlib import Path
import hashlib, os, sys, subprocess, json

w, repo = map(lambda p: Path(p).resolve(), sys.argv[1:])
env = dict(os.environ, LEAN_PATH=str(w / "lib"), PATCHELF_BIN=str(w / "vm-case"))
results = {}
for case in [
    "56-cli-flag-driver",
    "59-program-path-bytes",
    "60-cli-path-occurrences",
    "61-cli-program-roles",
]:
    path = w / (case + ".sh")
    data = subprocess.check_output(
        [
            "git",
            "-C",
            repo,
            "show",
            "7a42dc63f01d38cd2071615a70e5900da80a5789:lean/tests/cases/" + case + ".sh",
        ]
    )
    path.write_bytes(data)
    p = subprocess.run(["sh", path], env=env, capture_output=True, text=True)
    results[case] = [hashlib.sha256(data).hexdigest(), p.returncode, p.stderr.strip()]
    (w / "suites.json").write_text(json.dumps(results, indent=2))
    print(case, p.returncode, flush=True)
    assert p.returncode == 0, p.stderr
