"""Scan literal generated-name uses in reachable tracked Lean files and packed source snapshots."""
import argparse,gzip,io,json,re,subprocess,tarfile
from pathlib import Path
p=argparse.ArgumentParser(description=__doc__)
p.add_argument("--repo",type=Path,required=True)
p.add_argument("--ref",default="9895898e")
args=p.parse_args()
def git(*words):return subprocess.check_output(["git","-C",args.repo,*words])
rx=re.compile(r"\b(Extent\.(?:mk|rec|recOn|casesOn|noConfusion(?:Type)?|ctorIdx|address|offset|size|fits|mapping|noWrap)|(?:dynamicPrefix|mapExtent|readDynamic|selector)\.(?:eq_\d+|eq_def|induct|match_\d+))\b")
results={};counts={"lean":0,"tar-lean":0,"json-source":0,"archive":0}
def scan(data,name,kind):
    counts[kind]+=1
    hits=[(i,l.strip()) for i,l in enumerate(data.splitlines(),1) if rx.search(l)]
    if hits:results[name]=hits
def walk_json(node,path):
    if isinstance(node, str):
        if re.search(r"(?m)^import\s+\w+",node) and "\n" in node:scan(node,path,"json-source")
    elif isinstance(node,dict):
        for k,v in node.items():walk_json(v,path+"/"+k)
    elif isinstance(node,list):
        for i,v in enumerate(node):walk_json(v,path+"/"+str(i))
def packed(data,path):
    counts["archive"]+=1
    body=gzip.decompress(data)
    try:
        js=json.loads(body)
    except (ValueError,UnicodeError):
        try:
            with tarfile.open(fileobj=io.BytesIO(body),mode="r:") as tar:
                for e in tar:
                    if e.isfile() and e.name.endswith(".lean"):
                        scan(tar.extractfile(e).read().decode(),path+"/"+e.name,"tar-lean")
        except tarfile.ReadError:
            pass
    else:walk_json(js,path)
for item in git("ls-tree","-rz",args.ref).split(b"\0"):
    if not item:continue
    meta,raw=item.split(b"\t",1);path=raw.decode()
    if path.endswith((".lean",".gz")):
        data=git("cat-file","blob",meta.split()[-1])
        if path.endswith(".lean"):scan(data.decode(),path,"lean")
        else:packed(data,path)
print(json.dumps({"ref":git("rev-parse",args.ref).decode().strip(),"counts":counts,"hits":results},indent=2))
