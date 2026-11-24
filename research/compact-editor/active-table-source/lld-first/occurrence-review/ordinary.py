"""Run both ordinary Automake profiles on the occurrence-counted and typed disjoint readers."""
import argparse
from pathlib import Path
import runpy
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
NATIVE = "d160ac2ff808dd47273e18d65409895503c7b448de7ddc5756aa704ff937f3ff"
if __name__ == "__main__":
    suite = runpy.run_path(str(HERE.parent/"version-release/ordinary.py"))
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("candidate",type=Path)
    parser.add_argument("results",type=Path)
    parser.add_argument("--previous",type=Path,default=suite["ROOT"]/"editor/.lake/build/bin/patchelf-versioned")
    args = parser.parse_args()
    patch=HERE.parent/"occurrences/occurrences.patch"
    assert suite["digest"](args.candidate)==NATIVE
    assert suite["digest"](patch)=="f84ed10506f923ef29cfb7ef3c6cad822fa9495f801997d28965361d86f4d4c5"
    with patch.open() as src:
        delta=sum(1 if l.startswith("+") else -1 if l.startswith("-") else 0
                  for l in src if not l.startswith(("+++","---")))
    suite["VERSIONS"][NATIVE]=(suite["TYPED"],patch,delta)
    stock=suite["load"](suite["OLD"]/"stock.json.gz")
    with TemporaryDirectory(prefix="patchelf-version-occurrence-suite-") as stage:
        w=Path(stage)
        suite["prepare"](w,args.candidate.resolve(),args.previous.resolve(),stock)
        suite["collect"](w,args.results.resolve(),stock)
