# Cache-guarded growing FORCE on the matched native suite

`779d9fe0b50651aa3a71ef93a8f6fcb2aed2895d` repeats all 160 earlier named outcomes. The 74 upstream commands had 65 passes and 9 skips. The 86 local commands had 85 passes and 1 skip. The seeded upstream property script completed 25 passes, zero failures and six skipped generated inputs in 31 attempts. The 63 initial fixture hashes, all traced scripts and tools, skip diagnostics, independent invalid-ELF output and local hello fixture match 027b. The two suites and the independent invalid-ELF invocation all exited zero. These tests ran on the source-matched normal executable.

The installed-file comparison reproduces all 42 per-source outcomes, command output digests, ordered role reads, libssl provider selection/withdrawal, and both libzstd object readings in the preceding 0739 report. Forty old 027b successes are byte-identical. The repaired growing command publishes the Conda libzstd file with SHA-256 `7cb3bc1b3985de149b016e8d6732fa12085b5ddd4c905a8439e820f6fe3362ee`, checks version 10507 and retains both zero-valued exported objects. The pathless Nix loader still refuses with its destination sentinel preserved. The installed-file and standard suites do not themselves cover the three constructed stale-cache controls, which the product owner's separate regression replay exercises.

The verified native archive is `~/.cache/patchelf-research/verified-native/e09d100b03777b23a00b6370dd4ac800b8bbfdc07adf88f90945799aa7f40cbd/patchelf.zst`. Decompression reproduced the full executable digest. To rerun the two matrices with the preceding script and the enclosed records, supply this executable or the compressed archive.

```sh
python3 - "$REPO" "$EDITOR" <<'PY'
from pathlib import Path
import runpy, sys
report = Path.cwd()
sys.path.insert(0, str(report.parent))
replay = runpy.run_path(str(report.parent / "replay.py"))
import tempfile, shutil
with tempfile.TemporaryDirectory() as tmp:
    prefix = Path(tmp)
    for name in ("suite.json.gz", "corpus.json.gz"):
        (prefix/name).symlink_to(report/name)
    (prefix/"corpus.py").symlink_to(report.parent/"corpus.py")
    replay["main"].__globals__["HERE"] = prefix
    replay["main"]()
PY
```
