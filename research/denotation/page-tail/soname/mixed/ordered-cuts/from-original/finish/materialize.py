"""Reconstruct the existing encoder-inverse sources used by the selected restoration proof."""
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
REPO = next(path for path in HERE.parents if (path / "research/current-plan.json").is_file())
PRIOR = REPO / "research/denotation/page-tail/typed/product-case77/masked-section-layout/from-original"


def materialize(dest: Path):
    """Populate a fresh directory with the encoder-inverse source tree and restoration proofs."""
    sys.dont_write_bytecode = True
    dest.mkdir(parents=True, exist_ok=True)
    recipe = runpy.run_path(str(PRIOR / "replay.py"))
    family = PRIOR / "original-validity"
    encoded = PRIOR.parent / "encoded-validity"

    def patch(path):
        subprocess.run(["patch", "--quiet", "-p0", "-i", path], cwd=dest, check=True)

    with tempfile.TemporaryDirectory(prefix="elf-encoder-sources-") as temp:
        archive, prior, audit = recipe["old_sources"](Path(temp))
        for module, origin in recipe["ORIGINS"].items():
            kind = origin["kind"]
            if kind == "product":
                continue
            relative = Path(*module.split(".")).with_suffix(".lean")
            if kind == "git":
                contents = subprocess.check_output([
                    "git", "-C", REPO, "show", origin["commit"] + ":" + origin["path"],
                ])
                (dest / relative).write_bytes(contents)
            else:
                bases = {"5da": prior / relative, "baseline": archive / origin.get("path", ""),
                         "file": PRIOR / relative}
                shutil.copyfile(bases[kind], dest / relative)
        patch(PRIOR / "growing.patch")
        shutil.copyfile(family / "TypedReadback.lean", dest / "TypedReadback.lean")
        for module in ("FamilyInput", "OriginalFamily", "LayoutValidity", "PoolValidity"):
            shutil.copyfile(encoded / (module + ".lean"), dest / (module + ".lean"))
        patch(family / "family.patch")
        shutil.copyfile(archive / "stored/MovedParse.lean", dest / "MovedParse.lean")
        for module in ("UniformFamily", "PatchReads", "Commute"):
            shutil.copyfile(encoded / "uniform" / (module + ".lean"), dest / (module + ".lean"))
        patch(PRIOR / "encoder-inverse/roundtrip.patch")
        shutil.copyfile(audit, dest / "AuditTemplate")
    for module in ("SupportedFinish", "SymbolSupport"):
        shutil.copyfile(HERE / (module + ".lean"), dest / (module + ".lean"))
