"""Compare exact registered observations from the two Lean interpreters."""
import argparse, ast, hashlib, json, re
from pathlib import Path
p=argparse.ArgumentParser()
for k in ["production","research","manifest"]: p.add_argument("--"+k,type=Path,required=True)
args=p.parse_args()
def records(path):
    pieces=re.split(r'(?m)^(?=\(")',path.read_text())
    return dict((entry[0],tuple(entry[1:])) for item in pieces if item for entry in
                [ast.literal_eval(re.sub(r'\bsome |\bnone\b',lambda m: '' if m[0]=='some ' else 'None',item))])
def digest(x): return hashlib.sha256(x).hexdigest()
prod,res=records(args.production),records(args.research)
assert prod == res
manifest=json.loads(args.manifest.read_text()); cases=[]
def namesInfo(ns): return {"count":len(ns),"noName":ns.count(None),"namedEmpty":ns.count([])}
for case in manifest:
    source,middle=map(lambda key: Path(case[key]),["source","middle"])
    a,b=prod[str(source)],prod[str(middle)]
    assert len(a)==len(b)==3 and a[0]==[] and b[0]==[(29,list(case["text"].encode()))] and a[1:]==b[1:]
    if "final" in case: assert prod[case["final"]] == a
    if case["label"]=="named-empty": assert a[2].count([])==1 and a[2].count(None)==2
    if case["label"]=="zero-index control": assert a[2].count([])==0 and a[2].count(None)==3
    cases.append({"label":case["label"],"text":case["text"],"src":digest(source.read_bytes()),"dst":digest(middle.read_bytes()),
        "retainedEntries":len(a[1]),"names":namesInfo(a[2]),"sourceMeaning":digest(repr(a).encode()),"targetMeaning":digest(repr(b).encode())})
print(json.dumps({"sameFileReads":len(prod),"checked":cases},indent=2))
