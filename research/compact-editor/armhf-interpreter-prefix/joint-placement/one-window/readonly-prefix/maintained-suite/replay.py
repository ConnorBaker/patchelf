"""Run the unmodified comparison using a supplied pinned executable for its upstream fixture."""
import argparse
from pathlib import Path
import sys

ap = argparse.ArgumentParser(description=__doc__)
ap.add_argument("reference", type=Path)
ap.add_argument("candidate", type=Path)
ap.add_argument("scanner", type=Path)
ap.add_argument("--after-i386-diagnostic", action="store_true",
                help="Run other checks after separately reproducing the RX-specific i386 assertion")
args=ap.parse_args()
root=next(p for p in Path(__file__).resolve().parents if (p/"editor/tests/comparison.py").is_file())
sys.path.insert(0,str(root/"editor/tests"))
import comparison

reference=args.reference.resolve()
comparison.upstream=lambda work:reference
if args.after_i386_diagnostic:
    # The six-request i386 comparison is recorded separately for this run.
    comparison.i386_paths.check=lambda *xs:print("Separate i386 file/guest comparison")
sys.argv=["comparison.py",str(args.candidate.resolve()),"--nix-scanner",str(args.scanner.resolve())]
comparison.main()
