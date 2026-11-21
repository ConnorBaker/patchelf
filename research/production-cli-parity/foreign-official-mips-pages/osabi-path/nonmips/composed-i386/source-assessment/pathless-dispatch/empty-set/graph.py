import hashlib, os, subprocess
from pathlib import Path

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def graph(roots):
    tiers = [Path(x).resolve() for x in os.environ["LEAN_PATH"].split(os.pathsep)]
    records = {}
    def one(name):
        if name in records:
            return
        rel = Path(*name.split("."))
        tier = next(t for t in tiers if (t / rel.with_suffix(".olean")).is_file())
        src, obj = (tier / rel.with_suffix(ext) for ext in (".lean", ".olean"))
        direct = []
        for line in subprocess.check_output(["lean", "--deps", str(src)], text=True).splitlines():
            obj_dep = Path(line)
            for tt in tiers:
                if obj_dep.is_relative_to(tt):
                    direct.append(".".join(obj_dep.relative_to(tt).with_suffix("").parts))
                    break
        records[name] = {"source": sha(src), "olean": sha(obj), "lines": len(src.read_bytes().splitlines()),
                         "nonblank": sum(bool(x.strip()) for x in src.read_bytes().splitlines()),
                         "imports": direct}
        for child in direct:
            one(child)
    for m in roots:
        one(m)
    return records
