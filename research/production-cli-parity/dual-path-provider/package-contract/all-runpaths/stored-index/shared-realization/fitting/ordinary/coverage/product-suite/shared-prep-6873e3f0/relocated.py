"""Load the actual OS-byte-40 publication before and after relocating its package."""
import argparse
import hashlib
import json
from pathlib import Path
import runpy

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    for item in ("consumer-packet","emitted","provider","report"):
        ap.add_argument("--"+item,required=True,type=Path)
    args=ap.parse_args()
    expected=json.loads((args.consumer_packet/"os-witness.json").read_text())
    api=runpy.run_path(str(args.consumer_packet/"package.py"))
    prior=expected["files"]["qualified-move"]
    assert hashlib.sha256(args.emitted.read_bytes()).hexdigest()==prior["sha256"]
    assert args.emitted.read_bytes()[40]==32
    observed=api["compare"]({"qualified-move":args.emitted},args.provider)
    assert observed["files"]=={"qualified-move":prior}
    assert observed["provider_sha256"]==expected["provider_sha256"]
    assert observed["runs"]==[r for r in expected["runs"] if r["file"]=="qualified-move"]
    args.report.write_text(json.dumps(observed,indent=2)+"\n")

if __name__=="__main__":
    main()
