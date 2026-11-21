"""Replay the bounded i386 reader certificate with existing exact product artifacts."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOTS = ["PairedRetention", "MappedPath", "SourceCases", "Trial", "HeaderOnly", "HeaderCases"]
OLD = dict(AssignedSlice="3741aa370947ea8daa12ea3e59797e26335fe968", Frame="571966870bee43d0ba2cfa8af22021ec1251a32e",
           Headers="717425e4d139390f6d4c216690933a7d736c569f", Relocations="4e1dc4eb49d8cb014356ebd35d9fa5e4e1faa392",
           RoleSource="b2635477008d5f44fc69dfadffc2536ab6d2622b", RelocationRoles="b1a69794bb8dfe1953b501826e8dad1ba445ba28",
           InstallReader="2479398a4393d00499300812239274529f840a1c", RowDecoder="eb14377a6b66c199b82cfcfce4b79841d20ab3f9")
ORDER = list(OLD) + ["Prefix","SpliceWindow","PlacedFields","WorldGeometry","ProjectedView","GeometrySource","ProjectedDynamic",
                     "PairRecords","ElectedRecords","PairedRetention","MappedPath","HeaderOnly"]
ORDER.remove("Prefix")
ORDER.insert(ORDER.index("ProjectedView"), "Prefix")
def hashfile(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    for arg in ("sdk", "lib", "repo"):
        ap.add_argument("--" + arg, required=True, type=Path)
    ap.add_argument("--record", action="store_true")
    a = ap.parse_args()
    sdk, lib, repo = (getattr(a, k).resolve() for k in ("sdk", "lib", "repo"))
    def git(*args):
        return subprocess.check_output(["git","-C",repo,*args])
    with tempfile.TemporaryDirectory(prefix="i386-projection-") as tmp:
        w = Path(tmp)
        env = dict(os.environ, LEAN_PATH=f"{w}:{lib}", PATH=str(sdk)+os.pathsep+os.environ["PATH"], WIRE_CASE=str(w))
        def lean(*args):
            return subprocess.check_output([sdk/"lean",*args], cwd=w, env=env, text=True)
        for m, blob in OLD.items():
            (w/(m+".lean")).write_bytes(git("cat-file","blob",blob))
        for f in (HERE/"source").glob("*.lean"):
            (w/f.name).write_bytes(f.read_bytes())
        (w/"original").write_bytes(git("show","2b4b49d3:tests/no-rpath-prebuild/no-rpath-i386"))
        assert hashfile(w/"original")=="abdb6ce248db3287480d717f258fa270b4d3c4bf46754e0b2fa9a69c4f760f70"
        for m in ORDER:
            print(lean("-DwarningAsError=true","-o",m+".olean",m+".lean"),end="")
        for m in ["PairedRetention","MappedPath","HeaderOnly"]:
            subprocess.run([sdk/"leanchecker",m],cwd=w,env=env,check=True)
        assert lean("--run","SourceCases.lean","original")== (HERE/"source-cases.log").read_text()
        assert lean("--run","HeaderCases.lean","original")=="header 0: true\nheader 3: true\nheader 9: false\n"
        assert lean("Trial.lean")== (HERE/"trial.log").read_text()
        modules={}
        def visit(m):
            if m in modules:
                return
            base = w if (w/(m+".lean")).is_file() else lib
            stem=m.replace(".","/")
            f=base/(stem+".lean")
            deps={}
            for line in lean("--deps",str(f)).splitlines():
                o=Path(line)
                for root in [w, lib]:
                    if o.is_relative_to(root):
                        dep=".".join(o.relative_to(root).with_suffix("").parts)
                        deps[dep]=hashfile(o)
                        break
            facets={ext:hashfile(p) for ext in [".olean",".olean.private",".olean.server",".ir"]
                    if (p:=base/(stem+ext)).is_file()}
            lines=f.read_bytes().splitlines()
            modules[m]=dict(source=hashfile(f),facets=facets,direct=deps,
                            physical=len(lines),nonblank=sum(bool(s.strip()) for s in lines))
            for dep in deps:
                visit(dep)
        for root in ROOTS:
            visit(root)
        def cone(m):
            seen={m}
            for dep in modules[m]["direct"]:
                seen.update(cone(dep))
            return seen
        def costs(names):
            return [len(names),sum(modules[n]["physical"] for n in names),sum(modules[n]["nonblank"] for n in names)]
        cs={m:costs(cone(m)) for m in ROOTS}
        cs["jointReaders"]=costs(cone(ROOTS[0])|cone(ROOTS[1]))
        stamp=dict(modules=modules,costs=cs,sdk=hashfile(sdk/"lean"),
                   outputs={f.name:hashfile(f) for f in w.glob("emitted-*")})
        record=HERE/"bindings.json.gz"
        if a.record:
            record.write_bytes(gzip.compress(json.dumps(stamp,sort_keys=True).encode(),mtime=0))
        else:
            assert json.loads(gzip.decompress(record.read_bytes()))==stamp
        print(json.dumps(cs,sort_keys=True))
if __name__=="__main__":
    main()
