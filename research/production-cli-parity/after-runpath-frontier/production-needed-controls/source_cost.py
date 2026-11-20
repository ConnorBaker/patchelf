"""Count repository Lean sources and actual transitive production imports at each recorded revision."""
import argparse
import json
import re
import subprocess
from pathlib import Path

parser = argparse.ArgumentParser()
parser.add_argument("repository", type=Path)
args = parser.parse_args()


def git(*args_):
    return subprocess.check_output(["git", "-C", args.repository, *args_]).decode()


def measure(revision):
    rev = git("rev-parse", revision).strip()
    files = [f for f in git("ls-tree", "-r", "--name-only", rev, "lean").splitlines() if f.endswith(".lean")]
    text = {f: git("show", rev + ":" + f) for f in files}
    def count(paths):
        lines = [line for f in paths for line in text[f].splitlines()]
        return {"files": len(paths), "physical": len(lines), "nonblank": sum(bool(line.strip()) for line in lines)}

    def imports(root):
        pending, seen = [root], set()
        while pending:
            path = pending.pop()
            if path not in text or path in seen:
                continue
            seen.add(path)
            for imports in re.findall(r"^(?:(?:private|public|meta)\s+)*import\s+([^\n]+)", text[path], re.M):
                for name in imports.split("--", 1)[0].split():
                    pending.append("lean/" + name.replace(".", "/") + ".lean")
        return count(seen)

    return {"commit": rev, "all_tracked_lean": count(files),
            "public_Main": imports("lean/Patchelf/Main.lean"),
            "NeededReplacement": imports("lean/Patchelf/Elf/NeededReplacement.lean"),
            "StoredNeeded": imports("lean/Patchelf/Elf/StoredNeeded.lean")}


print(json.dumps({rev: measure(rev) for rev in ["87ac76c", "443348f", "c9cdcea", "5318f52"]}, indent=2))
