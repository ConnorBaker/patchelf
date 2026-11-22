"""Compare both publication constructors on a warm a2d8 product and bound typed prefix."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import statistics
import struct
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
PUBLIC = HERE.parents[2] / "prefix-publication"
SDK = Path.home()/".cache/patchelf-research/sdk-recovery-20261120/lean-4.29.1-linux_aarch64/bin"
ORIGINAL = Path("/nix/store/nhphqkv18x8fpf3flz0bsm1h554pawn7-glibc-2.44-57/lib/ld-linux-aarch64.so.1")
GEOMETRY = "CoverLookup PrefixSupport DeclaredPrefix PrefixLayout PrefixValidity".split()
RELOCATIONS = "ShiftedRelocations CoordFrame PrefixRelocations".split()
OTHER = "ProjectionOnce Inclusion".split()
ERROR = "output sections overlap each other or the section header table"

def digest(data):
    return hashlib.sha256(data).hexdigest()

def projected_caller(text):
    for a,b in [("import PrefixValidity","import ProjectionOnce"),
                ("m.geometry o.parsed","m.once n.isValid"),("wire n.isValid","wire")]:
        assert a in text
        text=text.replace(a,b)
    return text

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("prefix",type=Path,nargs="+",help="one or more source/facet-bound typed and product tiers")
    ap.add_argument("--sdk",type=Path,default=SDK)
    ap.add_argument("--source",type=Path,default=ORIGINAL)
    ap.add_argument("--report",type=Path)
    ap.add_argument("--times",type=Path)
    a=ap.parse_args()
    prefixes=[x.resolve() for x in a.prefix]
    known=json.loads(gzip.decompress((PUBLIC/"bindings.json.gz").read_bytes()))
    known.update(json.loads((PUBLIC/"improved.json").read_text()))
    with tempfile.TemporaryDirectory(prefix="elf-geometry-replay-") as tmp:
        d=Path(tmp)
        sdk=a.sdk.resolve()
        env={"PATH":str(sdk)+":"+os.environ["PATH"],"LEAN_PATH":str(d)}
        def run(*args,rc=0):
            r=subprocess.run(args,cwd=d,env=env,text=True,capture_output=True)
            if r.returncode!=rc: raise RuntimeError((args,r.returncode,r.stdout,r.stderr))
            return r
        def node(n):
            folder=d/n.replace(".","/")
            src=folder.with_suffix(".lean")
            paths=[Path(l) for l in run(sdk/"lean","--deps",src).stdout.splitlines()]
            deps=[str(p.relative_to(d).with_suffix("")).replace("/",".") for p in paths if p.is_relative_to(d)]
            facets={s:digest(folder.with_suffix(s).read_bytes()) for s in [".olean",".olean.private",".olean.server",".ir"] if folder.with_suffix(s).is_file()}
            return dict(src=digest(src.read_bytes()),facets=facets,imports=sorted(set(deps)),lines=len(src.read_bytes().splitlines()))
        for n,k in known.items():
            if n in GEOMETRY+RELOCATIONS+["PrefixPublication"]: continue
            file=Path(n.replace(".","/"))
            for suffix,h in {".lean":k["src"],**k["facets"]}.items():
                dst=d/file.with_suffix(suffix);dst.parent.mkdir(parents=True,exist_ok=True)
                v=next((p/file.with_suffix(suffix) for p in prefixes if (p/file.with_suffix(suffix)).exists()
                        and digest((p/file.with_suffix(suffix)).read_bytes())==h),None)
                if v is None: raise ValueError((n,suffix,h))
                try: os.link(v,dst)
                except OSError: shutil.copyfile(v,dst)
        def build(n,text=None):
            source=d/(n+".lean")
            if text is not None: source.write_text(text)
            run(sdk/"lean","-DwarningAsError=true","-o",n+".olean",n+".lean")
        for n in GEOMETRY+OTHER+RELOCATIONS+["PrefixPublication"]:
            p=HERE if n in GEOMETRY+OTHER else PUBLIC/"relocations" if n in RELOCATIONS else PUBLIC
            build(n,(p/(n+".lean")).read_text())
        nodes={n:node(n) for n in [*known,*OTHER]}
        for n,k in known.items():
            v=nodes[n]
            assert v=={i:(sorted(k[i]) if i=="imports" else k[i]) for i in v},(n,v,k)
        def kernel(n):
            run(sdk/"leanchecker","--fresh",n)
        kernel("Inclusion")
        kernel("PrefixPublication")
        def cost(roots,graph):
            reached=set()
            def add(n):
                if n in reached: return
                reached.add(n)
                for dep in graph[n]["imports"]: add(dep)
            for n in roots:add(n)
            return dict(modules=len(reached),lines=sum(graph[n]["lines"] for n in reached),
                        imports=sum(len(graph[n]["imports"]) for n in reached))
        roots=["Patchelf.Main","PrefixPublication"]
        report={"structural":cost(roots,nodes),"geometry":{n:nodes[n] for n in GEOMETRY+OTHER}}
        names=GEOMETRY+OTHER
        audit='import Inclusion\nimport Lean\nopen Lean Elab Command\nrun_elab do\n  let e ← getEnv\n  let mut c := 0\n  for (n,_) in e.constants.toList do\n    let some i := e.getModuleIdxFor? n | continue\n    if ['+','.join('`'+n for n in names)+'].contains e.header.moduleNames[i]! then\n      let a ← Lean.collectAxioms n\n      unless a.all ([``propext,``Classical.choice,``Quot.sound].contains ·) do throwError m!"{n} {a}"\n      c := c+1\n  logInfo m!"standard {c}"\n'
        (d/"Audit.lean").write_text(audit)
        report["axiom_audit"]=run(sdk/"lean","-DwarningAsError=true","Audit.lean").stdout.strip()
        (d/"MainCase.lean").write_text("import Patchelf.Main\n")
        src=a.source.read_bytes()
        assert digest(src)=="564e872167ba513129451a5b2d000fdd001c2db92cb9ddfd213473e2db5cc7e1"
        (d/"original").write_bytes(src)
        row=struct.unpack_from("<Q",src,40)[0]+20*64
        for name,fields in [("adjacent",[(32,20)]),("section-cross",[(32,21)]),
                            ("repaired",[(24,0x848),(32,1)]),("anchor",[(8,2),(24,0x2ea31),(32,0)])]:
            b=bytearray(src)
            for off,val in fields:struct.pack_into("<Q",b,row+off,val)
            (d/name).write_bytes(b)
        fixtures=["original","elected1","adjacent","section-cross","repaired","anchor"]
        cases={}
        for name in fixtures:
            arg="$ORIGIN/plugins" if name=="elected1" else "$ORIGIN/../lib"
            out=d/(name+".out");out.write_bytes(b"SENT");out.chmod(0o640)
            bad=name=="section-cross"
            cli=run(sdk/"lean","--run","MainCase.lean","--add-rpath",arg,"--output",out,name,rc=int(bad))
            assert cli.stderr==("patchelf: "+ERROR+"\n" if bad else "") and not cli.stdout
            w=run(sdk/"lean","--run",HERE/"WireCase.lean",name,arg,"refused" if bad else out)
            expected="surviving original section or directory overlap" if bad else "original LOAD coverage" if name=="anchor" else None
            r=run(sdk/"lean","--run",PUBLIC/"PublicationCase.lean",name,arg,
                  "refusal" if expected else "repeat" if name=="elected1" else "first",expected or out)
            cases[name]=dict(source=digest((d/name).read_bytes()),destination=digest(out.read_bytes()),
                             raw=digest((d/"proposal" if bad else out).read_bytes()),
                             geometry_observer=w.stdout.splitlines(),source_publication=r.stdout.strip())
            if name=="original":(d/"elected1").write_bytes(out.read_bytes())
        original_caller=(PUBLIC/"PrefixPublication.lean").read_text()
        build("PrefixPublication",projected_caller(original_caller));kernel("PrefixPublication")
        nodes["PrefixPublication"]=node("PrefixPublication")
        report["projected_caller"]=nodes["PrefixPublication"]
        report["projected"]=cost(roots,nodes)
        report["projected_with_source_inclusion"]=cost(roots+["Inclusion"],nodes)
        for name in fixtures:
            bad=name=="section-cross"
            arg="$ORIGIN/plugins" if name=="elected1" else "$ORIGIN/../lib"
            r=run(sdk/"lean","--run",PUBLIC/"PublicationCase.lean",name,arg,
                  "refusal" if bad else "repeat" if name=="elected1" else "first",ERROR if bad else d/(name+".out"))
            cases[name]["projected_publication"]=r.stdout.strip()
        report["cases"]=cases
        if a.times:
            rows=[list(map(int,l.split())) for l in run(sdk/"lean","--run",HERE/"GeometryBench.lean","6",*fixtures).stdout.splitlines()]
            assert all(n==36 and hits==(24 if m==0 else 30) for m,n,hits,ns in rows)
            medians={name:statistics.median(ns/n for m,n,hits,ns in rows if m==i) for i,name in enumerate(["structural","projected","reparse"])}
            a.times.write_text(json.dumps(dict(samples=rows,median_ns=medians),indent=2)+"\n")
        encoded=json.dumps(report,indent=2)+"\n"
        sealed=HERE/"verified.json"
        if sealed.exists() and json.loads(encoded)!=json.loads(sealed.read_text()):
            raise ValueError("source, imports, interfaces, cases, or complete observations disagree with the recorded comparison")
        if a.report: a.report.write_text(encoded)
        else: print(encoded,end="")

if __name__=="__main__": main()
