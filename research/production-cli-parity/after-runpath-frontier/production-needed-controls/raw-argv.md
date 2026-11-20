# Raw old name at the public replacement command

The stored-substitution contract takes byte names. The public flag parser can lose them before the constructor receives the request. On the joined AArch64 build `5318f52`, replacing a literal operand starting with FF returned success and left the old dependency in place. The upstream command on the identical source and argv restored the intended name, and the resulting executable ran. This failure concerns input argument interpretation, independently of the proved two-pool substitution.

| Observation | Upstream 2b4b49d | Joined Lean 5318f52 |
|---|---|---|
| Edit exit, stderr | 0, empty | 0, empty |
| First line from print-needed, hex bytes | 6c6962632e736f2e36 | ff6962632e736f2e36 |
| Execution on the original AArch64 host | 0 | 127, missing FF-prefixed library |
| SHA-256 of emitted file | 4414cb9d79fd0dd1f20a72ee583a496bddbc8d7aa945e9bffaaa1833bb34d18d | f0d151ad69e0090e4389567f11da7f435029781870846ed5b133e23f76a04128 |

Use the pinned AArch64 true input below and two distinct new destinations. It contains one occurrence of the complete libc name. Python's bytes argv interface passes the FF literally. The second dependency remains `ld-linux-aarch64.so.1` in both outputs. [Joined operation, source domain and existing flag controls](README.md)

```python
import hashlib
import os
from pathlib import Path
import subprocess
import tempfile

work = Path(tempfile.mkdtemp())
original = Path("/usr/bin/true").read_bytes()
assert hashlib.sha256(original).hexdigest() == "a82c1b5fd392d72148d53992a860224ff3753cb2dc8909e9bdd1620e54ee1b88"
good, bad = b"libc.so.6", b"\xffibc.so.6"
assert original.count(good + b"\0") == 1
source = work / "source"
source.write_bytes(original.replace(good + b"\0", bad + b"\0"))
source.chmod(0o755)
for label in ["REFERENCE_PATCHELF", "LEAN_PATCHELF"]:
    exe = os.environ[label]
    target = work / label
    subprocess.run([exe, "--replace-needed", bad, good, "--output", target, source], check=True)
    print(label, subprocess.check_output([exe, "--print-needed", target]).hex(),
          subprocess.run([target], capture_output=True).returncode)
```

A complementary control changes the wrong dependency. Prepare true with upstream replacing `libc.so.6` with the genuine UTF-8 name whose bytes begin EF BF BD and end in `ibc.so.6`. Then request replacement of FF followed by `ibc.so.6` with `libc.so.6`. Both tools exit zero. Upstream leaves the EF BF BD name intact (SHA-256 `620a9f80e9713e82bbd9fbd6cd42081f7e9754f1cb15ebb4f9d3921d42f1d464`). Lean changes the EF BF BD name to libc (SHA-256 `cf973b58dd0b1fae0b2c6221029c73d2552cfd5addfa85157c7d9aba7fbb488c`). Upstream print-needed supplied both output name observations. Preserving the distinct raw operands matters even when an actual dependency is valid UTF-8.
