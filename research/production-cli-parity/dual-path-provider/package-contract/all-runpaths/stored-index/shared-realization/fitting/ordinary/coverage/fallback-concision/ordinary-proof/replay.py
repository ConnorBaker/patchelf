"""Replay the original fitting theorem and the real native Bash command on the shared parse refactor."""
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
if __name__ == "__main__":
    prior=HERE.parents[1]/"fallback-proof/cached-successor"
    runpy.run_path(str(prior/"replay.py"))["main"](candidate="f2c1d1e99",parent=prior/"bindings.json.gz",
        ledger=HERE.parent/"normal-native/main.json.gz",native_bash=True)
