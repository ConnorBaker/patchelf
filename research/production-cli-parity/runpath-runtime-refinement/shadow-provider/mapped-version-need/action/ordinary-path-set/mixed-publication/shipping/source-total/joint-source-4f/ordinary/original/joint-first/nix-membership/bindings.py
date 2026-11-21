import hashlib
import json
from pathlib import Path
import subprocess
import sys

repo, nixsrc, cli = map(Path, sys.argv[1:])
commit = "602cd88e213913f64ce1183db959f55630db971d"
sha = lambda b: hashlib.sha256(b).hexdigest()
paths = [
    "src/libstore/path-references.cc", "src/libstore/references.cc", "src/libutil/archive.cc",
    "src/libstore/include/nix/store/path-references.hh", "src/libstore/build/derivation-builder-impl.cc"
]
files = [cli, Path("/nix/store/llaxmad0fxwg9a2izaw7bid76lnrnqcl-nix-store-pgo-2.36.0pre/lib/libnixstore.so.2.36.0"),
         Path("/nix/store/z4c33am7azjwsszi9hnxwnvz4l4r5nil-nix-util-pgo-2.36.0pre/lib/libnixutil.so.2.36.0"),
         Path("/nix/store/xvdh2wh8m6s78gfjb85gjyzb809rlchq-clang-wrapper-22.1.8/bin/clang++")]
driver = "research/production-cli-parity/installed-nix-version-needs/new-spelling/nar-regular-framing/frame.cc"
print(json.dumps({"nixRevision": commit, "gitSources": {p: sha(subprocess.check_output(["git", "-C", nixsrc, "show", commit+":"+p])) for p in paths},
    "files": {str(p): sha(p.read_bytes()) for p in files}, "driver": {driver: sha((repo / driver).read_bytes())},
    "nixVersion": subprocess.check_output([cli, "--version"], text=True).strip()}, sort_keys=True, indent=2))
