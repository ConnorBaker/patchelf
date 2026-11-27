"""Count reachable checkout-local Lean source, including the patched row definition."""
import re
import subprocess
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
ROOTS = (ROOT / "theory", ROOT / "editor", HERE, HERE.parent)
IMPORT = re.compile(r"^\s*(?:public\s+)?import\s+([\w.]+)", re.MULTILINE)


def closure(entries, use_intervals):
    modules = {}
    pending = list(entries)
    while pending:
        name = pending.pop()
        if name in modules:
            continue
        suffix = Path(*name.split(".")).with_suffix(".lean")
        file = next((root / suffix for root in ROOTS if (root / suffix).is_file()), None)
        if file is None:
            if name.startswith(("ElfTheory.", "Editor.")):
                raise FileNotFoundError(name)
            continue
        if use_intervals and name == "ElfTheory.Removal":
            source = subprocess.run(["patch", "--quiet", "--output=-", str(file),
                                     str(HERE / "removal.patch")], check=True,
                                    capture_output=True, text=True).stdout
        else:
            source = file.read_text()
        modules[name] = len(source.splitlines())
        pending.extend(IMPORT.findall(source))
    return modules


for label, entries, changed in [
    ("ordinary pair", ["ElfTheory.Replacement", "ElfTheory.Removal"], False),
    ("direct pair", ["CoreRouted"], True),
    ("selected command", ["ReplacementCmd"], False),
    ("selected command plus direct pair", ["ReplacementCmd", "CoreRouted"], True),
]:
    sources = closure(entries, changed)
    print(f"{label}: {len(sources)} local modules, {sum(sources.values())} Lean lines")
