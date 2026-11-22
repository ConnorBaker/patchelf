"""Build the joined original-only SET source result and replay the four GNU-ld subjects."""
import argparse, gzip, hashlib, json, os, re, runpy, shutil, subprocess as sp, tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
P = HERE.parent
MAPPED = runpy.run_path(str(P/"fresh-meaning/replay.py"))
PREFLIGHT = runpy.run_path(str(P/"stored-preparation/replay.py"))
SECTIONS = P/"linked-occurrence/actual-sections"
MATCHED = ["Patchelf.Main","Run","Transaction","Original","AcquireWindow","Try"]
OURS = ["Dispatch","Paired","Elections","Requested","WorldPairs","Elected","Accepted","Publication"]
sha = lambda b: hashlib.sha256(b).hexdigest()
def gz(p):
    return json.load(gzip.open(p))

def prepare(work,sdk,base,warm=False):
    """Reuse verified product facets, construct every active research module on a single search path."""
    work,sdk,base = map(Path,(work,sdk,base))
    lower=MAPPED["prepare"](work,sdk,base,warm,roots=())
    base_records = MAPPED["BOOT"]["modules"] | MAPPED["BUILD"]["recompiled"]
    sdk_hash=sha((sdk/"lean").read_bytes())
    assert sdk_hash == MAPPED["RECORD"]["sdk"]
    records={k:{"source":v["source"],"physical":v["physical"],"direct":sorted(set(v["direct"])),
                "facets":MAPPED["BUILD"]["recompiled"].get(k,{}).get("facets",MAPPED["BASE"]["facets"][k])}
             for k,v in base_records.items() if k in MAPPED["BASE"]["facets"]}
    def cmd(*xs,extra=None):
        p=sp.run(xs,cwd=lower,env=os.environ|{"LEAN_PATH":str(lower),"PATH":str(sdk)+":"+os.environ["PATH"]}|(extra or {}),
                 capture_output=True,text=True)
        if p.returncode:
            raise RuntimeError((xs,p.stdout,p.stderr))
        return p.stdout
    def source(n):
        if n in OURS or n=="CasesJoined":return (HERE/(n+".lean")).read_bytes()
        if n in ("SectionRun","SectionPair","StoredSections","RowPair"):return (SECTIONS/(n+".lean")).read_bytes()
        if n in PREFLIGHT["ORDER"]:return PREFLIGHT["source"](n).encode()
        if n in ("Run","Transaction"):return (P/(n+".lean")).read_bytes()
        if n=="Try":return (P/"returned-file/Try.lean").read_bytes()
        return MAPPED["source"](n)
    def build(n):
        if n in records:return
        data=source(n)
        rel=n.replace(".","/");q=lower/(rel+".lean");q.parent.mkdir(exist_ok=True,parents=True);q.write_bytes(data)
        imports=re.findall(r"^(?:public |meta )*import (?:all )?([A-Za-z0-9_.]+)",data.decode(),re.M)
        deps=sorted({k for k in imports if not (sdk.parent/"lib/lean"/(k.replace(".","/")+".olean")).is_file()})
        for k in deps: build(k)
        actual=sorted({'.'.join(Path(d).relative_to(lower).with_suffix('').parts) for d in
                        cmd(sdk/"lean","--deps",rel+".lean").splitlines() if Path(d).is_relative_to(lower)})
        assert actual==deps,(n,actual,deps)
        cmd(sdk/"lean","-DwarningAsError=true","-DmaxHeartbeats=200000","-o",rel+".olean",rel+".lean")
        fs={e:sha((lower/(rel+e)).read_bytes()) for e in [".olean",".olean.private",".olean.server",".ir"] if (lower/(rel+e)).exists()}
        records[n]=dict(source=sha(data),physical=len(data.splitlines()),direct=actual,facets=fs)
    for n in [*MATCHED,"Publication"]:build(n)
    def cone(roots):
        seen=set()
        def visit(n):
            if n not in seen:
                seen.add(n)
                for k in records[n]["direct"]:visit(k)
        for n in roots:visit(n)
        return dict(modules=len(seen),physical=sum(records[n]["physical"] for n in seen),
                    direct=sum(len(records[n]["direct"]) for n in seen))
    costs={n:cone([n]) for n in ("Patchelf.Main","Dispatch","OriginalPreparation","StoredSections","ActualMapped","Elected","Accepted","Publication")}
    for n in ("baseline","OriginalPreparation","StoredSections","ActualMapped","Elected","Accepted","Publication"):
        parent=[] if n=="baseline" else ["OriginalPreparation"] + ([n] if n!="OriginalPreparation" else [])
        costs["matched+"+n]=cone(MATCHED+parent)
    graph={"sdk":sdk_hash,"roots":costs,"modules":records}
    return lower,cmd,graph

def audit(lib, cmd, sdk, graph):
    nodes=graph["modules"];normal=MAPPED["BOOT"]["modules"]
    seen=set()
    def visit(n):
        if n not in seen:
            seen.add(n)
            for k in nodes[n]["direct"]:visit(k)
    visit("Publication")
    names=sorted(seen-set(normal))
    template=(P/"returned-file/Audit.lean").read_text()
    template=template.replace("import Applied","import Publication")
    a=template.index("  let ns := ");b=template.index("\n",a)
    text=template[:a]+"  let ns := ["+",".join("`"+n for n in names)+"]"+template[b:]
    (lib/"AuditJoined.lean").write_text(text)
    return cmd(sdk/"lean","-DwarningAsError=true","AuditJoined.lean")

def verify(work,sdk,base,warm=False):
    lib,cmd,graph=prepare(work,sdk,base,warm)
    assert graph==gz(HERE/"bindings.json.gz"),"actual source/import/facet mismatch"
    cmd(sdk/'leanchecker','--fresh','Publication')
    assert audit(lib,cmd,sdk,graph)==(HERE/"axioms.txt").read_text()
    pkg=runpy.run_path(str(P/'returned-file/replay.py'))
    pkg["cases"](work)
    sp.run(["python3",P.parents[1]/"make.py",work],cwd=MAPPED["REPO"],check=True)
    files=[work/(n+".so") for n in ("separated","overlap","all32","last31")]
    src=HERE/"CasesJoined.lean"
    certified=work/"certified";certified.mkdir()
    out=cmd(sdk/'lean','-DwarningAsError=true',src,extra={"ELF_QUALIFIED_OUTPUT":str(certified),"ELF_STORED_SOURCE_PATHS":"\n".join(map(str,files))})
    assert out==(HERE/"cases.out").read_text(),out
    dest=work/"outputs";dest.mkdir()
    normal=runpy.run_path(str(HERE/"ordinary.py"))["ordinary"](lib,sdk,work,dest)
    assert normal==json.loads((HERE/"normal.json").read_text()),normal
    for n,mask in [("last31",191),("overlap",0),("separated",191)]:
        assert (certified/(n+".so")).read_bytes()==(dest/f"{n}-fallback-{mask}").read_bytes()
    assert not (certified/"all32.so").exists()
    print(json.dumps(graph["roots"],indent=2))
if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("sdk",type=Path);p.add_argument("base",type=Path)
    p.add_argument("--warm",action="store_true",help="base is the verified 4ccd product tier; default is 15113183")
    a=p.parse_args()
    with tempfile.TemporaryDirectory(prefix="stored-publication-") as d:
        verify(Path(d),a.sdk.resolve(),a.base.resolve(),a.warm)
