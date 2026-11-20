import argparse
import json
from pathlib import Path

def count(files):
    texts = [f.read_text().splitlines() for f in files]
    return [len(files), sum(map(len, texts)), sum(bool(s.strip()) for t in texts for s in t)]

def inventory(project, root):
    mod = root.replace(".", "/")
    setup = json.loads((project / ".lake/build/ir" / (mod + ".setup.json")).read_text())
    names = sorted(set(setup["importArts"]) | {root})
    groups = {k: [] for k in ("product", "cli")}
    for name in names:
        rel = Path(name.replace(".", "/") + ".lean")
        product = name == "Patchelf" or name.startswith("Patchelf.")
        groups["product" if product else "cli"].append(
            (project if product else project / ".lake/packages/Cli") / rel
        )
    return {k: count(v) for k, v in groups.items()}

if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("lean", type=Path)
    args = p.parse_args()
    print(json.dumps({root: inventory(args.lean, root)
                      for root in ["Patchelf.CLI", "Patchelf.Main"]}, indent=2))
