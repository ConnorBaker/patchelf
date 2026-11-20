"""Run the package client and reference scanner on one real emitted ELF."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess

parser = argparse.ArgumentParser()
parser.add_argument("shape", choices=["cli", "lib"])
for name in ["source", "candidate", "nix", "provider", "scanner", "package"]:
    parser.add_argument(name, type=Path)
args = parser.parse_args()
package = args.package.resolve()
package.mkdir()
target = package / args.source.name
shutil.copyfile(args.candidate, target)
target.chmod(0o755)
providers = package / "providers"
providers.mkdir()
private = providers / args.provider.name
private.symlink_to(args.provider)
env = os.environ.copy()
for key in ["LD_LIBRARY_PATH", "LD_AUDIT", "LD_PRELOAD", "NIX_PATH", "NIX_REMOTE", "NIX_CONFIG",
            "NIX_USER_CONF_FILES", "NIX_CONF_DIR"]:
    env.pop(key, None)
env.update(HOME=str(package), LD_DEBUG="libs", NIX_USER_CONF_FILES="/dev/null", NIX_CONF_DIR=str(package/"no-config"))
if args.shape == "lib":
    env["LD_PRELOAD"] = str(target)
exe = target if args.shape == "cli" else args.nix
proc = subprocess.run([exe, "--extra-experimental-features", "nix-command", "--offline", "--store",
                       "dummy://", "store", "info", "--json"], env=env, capture_output=True)
initializers = re.findall(r"calling init: ([^\n]+)", proc.stderr.decode(errors="replace"))
selected = any(Path(v.strip()) == private for v in initializers)
def observed(path):
    data = path.read_bytes()
    return {"sha256": hashlib.sha256(data).hexdigest(), "size": len(data),
            "scan": subprocess.check_output([args.scanner, path, args.provider.parts[3]], text=True).strip()}
print(json.dumps({"old": observed(args.source), "new": observed(target), "exit": proc.returncode,
                  "stdout": proc.stdout.decode(), "private_provider": selected}))
if proc.returncode or not selected:
    raise SystemExit(1)
