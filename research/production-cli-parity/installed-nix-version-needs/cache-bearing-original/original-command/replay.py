"""Check the bound library and compile the public source-resource proof against it."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import subprocess

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("sdk", type=Path, help="directory containing bin/lean and bin/leanchecker")
parser.add_argument("work", type=Path, help="new directory for the three freshly compiled modules")
parser.add_argument("--library", required=True, action="append", type=Path,
                    help="repeat in resolution order for precompiled parent module roots")
parser.add_argument("--case", nargs=3, action="append", metavar=("ELF", "REQUEST", "EXPECTED"))
parser.add_argument("--cli-root", type=Path, help="checkout containing the CLI package pinned by the product manifest")
args = parser.parse_args()
packet = Path(__file__).resolve().parent
work = args.work.resolve()
parents = [p.resolve() for p in args.library]
sdk = args.sdk.resolve()
env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [work, *parents])),
           PATH=str(sdk / "bin") + os.pathsep + os.environ.get("PATH", ""))
records = json.loads(gzip.decompress((packet / "closure.json.gz").read_bytes()))
sources = json.loads(gzip.decompress((packet / "source-routes.json.gz").read_bytes()))

def digest(b):
    return hashlib.sha256(b).hexdigest()

repo = Path(subprocess.check_output(["git", "-C", packet, "rev-parse", "--show-toplevel"], text=True).strip())
product = json.loads((packet / "ordinary-results.json").read_text())["product"]
manifest = json.loads(subprocess.check_output(["git", "-C", repo, "show", product + ":lean/lake-manifest.json"]))
cli_rev = next(pkg["rev"] for pkg in manifest["packages"] if pkg["name"] == "Cli")
cli_root = args.cli_root or repo / "lean/.lake/packages/Cli"
local = {n for n, (where, _) in sources.items() if where == "packet"}
sdk_digests = {}
for name, record in records.items():
    where, rel = sources[name]
    if where == "packet":
        data = (packet / rel).read_bytes()
    elif where == "external-Cli-package":
        data = subprocess.check_output(["git", "-C", cli_root, "show", cli_rev + ":" + rel])
    else:
        data = subprocess.check_output(["git", "-C", packet, "show", where + ":" + rel])
    if digest(data) != record["sourceSha"]:
        raise ValueError("source hash mismatch for " + name)
    for rel, expected in record["sdk"].items():
        if rel not in sdk_digests:
            sdk_digests[rel] = digest((sdk / rel).read_bytes())
        if sdk_digests[rel] != expected:
            raise ValueError(f"SDK binding mismatch for {name}: {rel}")
    for dep, original in record["direct"].items():
        if any(records[dep]["facets"].get(suffix) != value for suffix, value in original.items()):
            raise ValueError(f"import binding mismatch for {name}: {dep}")
    if name in local:
        continue
    module = Path(*name.split("."))
    for suffix, expected in record["facets"].items():
        path = next((root / module.with_suffix(suffix) for root in parents
                     if (root / module.with_suffix(suffix)).is_file()), None)
        if path is None or digest(path.read_bytes()) != expected:
            raise ValueError(f"bound parent mismatch for {name}{suffix}")

work.mkdir(parents=True, exist_ok=False)
built = set()
def compile_leaf(name):
    if name in built or name not in local:
        return
    for parent in records[name]["direct"]:
        compile_leaf(parent)
    path = packet / (name + ".lean")
    obj = work / (name + ".olean")
    subprocess.run([sdk / "bin/lean", "-DwarningAsError=true", "-o", obj, path.name],
                   cwd=packet, env=env, check=True)
    if digest(obj.read_bytes()) != records[name]["facets"][".olean"]:
        raise ValueError("rebuilt artifact differs for " + name)
    built.add(name)

compile_leaf("OriginalResourceCase")
subprocess.run([sdk / "bin/leanchecker", "OriginalResourceCommand"], cwd=work, env=env, check=True)
for case in args.case or []:
    paths = [Path(p).resolve() for p in case]
    subprocess.run([sdk / "bin/lean", "--run", "OriginalResourceCase.lean", *paths],
                   cwd=packet, env=env, check=True)
print(f"verified {len(records)} modules and rebuilt {len(built)} public proof modules")
