import gzip, hashlib, json, os, pathlib, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
P=pathlib.Path
tiers=list(map(P,sys.argv[1].split(os.pathsep)))
roots=sys.argv[2:]
os.environ["LEAN_PATH"]=os.pathsep.join(map(str,tiers))
nodes={}
def follow(name):
    path=P(name.replace(".","/"))
    source=next(t/path.with_suffix(".lean") for t in tiers if (t/path.with_suffix(".lean")).is_file())
    artifact=next(t/path.with_suffix(".olean") for t in tiers if (t/path.with_suffix(".olean")).is_file())
    deps={}
    for line in subprocess.check_output(["lean","--deps",source],text=True).splitlines():
        actual=P(line)
        for t in tiers:
            if actual.is_relative_to(t):
                dep=".".join(actual.relative_to(t).with_suffix("").parts)
                deps[dep]=hashlib.sha256(actual.read_bytes()).hexdigest()
                break
    facets={}
    for ext in [".ir",".olean.private",".olean.server"]:
        f=artifact.with_suffix(ext)
        if f.is_file(): facets[ext]=hashlib.sha256(f.read_bytes()).hexdigest()
    byte=source.read_bytes()
    return name,dict(source=hashlib.sha256(byte).hexdigest(),artifact=hashlib.sha256(artifact.read_bytes()).hexdigest(),physical=len(byte.splitlines()),facets=facets,deps=deps)
front=set(roots)
with ThreadPoolExecutor(8) as pool:
    while front:
        nodes.update(pool.map(follow,sorted(front)))
        front={d for n in front for d in nodes[n]['deps']} - nodes.keys()
for n,a in nodes.items():
    for d,h in a['deps'].items(): assert h==nodes[d]['artifact'],(n,d)
def closure(rs):
    seen=set(rs)
    while True:
        after=seen|{d for n in seen for d in nodes[n]['deps']}
        if seen==after: break
        seen=after
    return len(seen),sum(nodes[n]['physical'] for n in seen),sum(len(nodes[n]['deps']) for n in seen)
print({r:closure([r]) for r in roots},'union',closure(roots))
with gzip.open(os.environ["LEDGER"],"wt") as f: json.dump(nodes,f,sort_keys=True)
