"""Count actual project sources imported by QualifyControls or the executable."""
import argparse
import hashlib
import json
import re
from pathlib import Path


def inventory(project, research):
    files = {p.stem:p for p in research.glob("*.lean")}
    files.update({".".join(p.relative_to(project).with_suffix("").parts):p for p in (project/"Patchelf").rglob("*.lean")})
    files["Patchelf"]=project/"Patchelf.lean"
    return files


def cone(files, root):
    todo=[root]; found={}; external=set()
    while todo:
        name=todo.pop()
        if name in found:
            continue
        source=files[name].read_bytes()
        imports=[]
        for line in source.decode().splitlines():
            matched=re.match(r"^\s*(?:(?:public|private|meta|all)\s+)*import\s+([^/\-]+)",line)
            if matched:
                imports.extend(matched[1].strip().split())
        external.update(x for x in imports if x not in files)
        found[name]={"sha256":hashlib.sha256(source).hexdigest(),"physical":len(source.splitlines()),
                     "nonblank":sum(bool(x.strip()) for x in source.splitlines())}
        todo.extend(x for x in imports if x in files)
    return {"modules":len(found),"physical":sum(x["physical"] for x in found.values()),
            "nonblank":sum(x["nonblank"] for x in found.values()),"external":sorted(external),"files":found}


def main():
    p=argparse.ArgumentParser(description=__doc__)
    for arg in ["original-product","candidate-product","original-research","candidate-research","out"]:
        p.add_argument("--"+arg,type=Path,required=True)
    args=p.parse_args()
    result={}
    for label,prod,res in [("original",args.original_product,args.original_research),("candidate",args.candidate_product,args.candidate_research)]:
        files=inventory(prod,res)
        result[label]={root:cone(files,root) for root in ["QualifyControls","Patchelf.Main"]}
    with args.out.open("x") as f:
        json.dump(result,f,indent=2);f.write("\n")


if __name__=="__main__":
    main()
