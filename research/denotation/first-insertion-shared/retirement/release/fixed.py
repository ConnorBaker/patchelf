"""Replay every fixed-PATH upstream script on the selected and preceding releases."""
import argparse
from pathlib import Path
import runpy
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = next(p for p in HERE.parents if (p/"editor/Main.lean").is_file())
full = runpy.run_path(str(ROOT/"research/compact-editor/active-table-source/lld-first/release-ledger/full-fixed.py"))
BASE = "10bfd8e4e809cff2f68263ddd231ad6f2e920dca"
SOURCE = "5d147ccf3513c13fc20c78b6f4af2b4c7f166661"
PREVIOUS = "9b821eb7745a95e4d90eab96832c42ed20ed2a608b0fd9dbe5dbd0c3266a880f"
NATIVE = "6d44a4884820132daff20cdde1b2fe2c67951884a3ce9f557ade465aef28e933"

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ("previous", "selected", "output"):
        parser.add_argument(arg, type=Path)
    args = parser.parse_args()
    previous, selected = args.previous.resolve(), args.selected.resolve()
    assert full["digest"](previous) == PREVIOUS and full["digest"](selected) == NATIVE
    full["replay"].__globals__.update(SOURCE=BASE, NATIVE=PREVIOUS)
    with TemporaryDirectory(prefix="patchelf-wire-suite-") as tmp:
        packet = full["replay"](Path(tmp), previous, SOURCE, selected)
        full["store"](args.output, packet)
