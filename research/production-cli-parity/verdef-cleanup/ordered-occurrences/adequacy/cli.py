"""Replay the preceding nine frozen inputs on original and candidate current production."""
import argparse,hashlib,json,subprocess
from pathlib import Path
ap=argparse.ArgumentParser(description=__doc__)
for n in ("inputs","old","candidate","out"):
    ap.add_argument("--"+n,type=Path,required=True)
a=ap.parse_args()
a.out.mkdir(parents=True,exist_ok=False)
def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
sources=json.loads((Path(__file__).resolve().parent.parent/"controls.json").read_text())["input_sha256"]
rows={}
for name,source_hash in sources.items():
    source=a.inputs/(name+".so")
    assert sha(source)==source_hash
    results={}
    for role,b in [("old",a.old),("candidate",a.candidate)]:
        target=a.out/(name+"-"+role+".so")
        proc=subprocess.run([b,"--set-rpath","/new","--output",target,source],capture_output=True)
        results[role]={"exit":proc.returncode,"output_sha256":sha(target) if target.exists() else None,
                       "stderr":proc.stderr.decode()}
    assert sha(source)==source_hash
    assert results["old"]==results["candidate"]
    rows[name]={"source":source_hash,"original_and_candidate":results["old"]}
(a.out/"results.json").write_text(json.dumps({"old":sha(a.old),"candidate":sha(a.candidate),"cases":rows},indent=2)+"\n")
