"""Exact public offers, file observations and printed application values on the combined search."""
import hashlib,json,runpy,shutil,sys
from pathlib import Path
from tempfile import TemporaryDirectory
R=Path(__file__).resolve().parent
m=runpy.run_path(str(R/"replay.py"));h,run,sha=m["h"],m["run"],m["sha"]
def check(native,originals,w):
    srcs={"exact":originals/"vexe-lld"} | {p.name:p for p in (originals/"matches").iterdir()}
    corpus=w/"corpus";corpus.mkdir()
    data={}
    for label,src in srcs.items():
        for n in ([205,2098,2099,8192] if label=="exact" else [205,8192]):
            for force in (False,True):
                path="/lib/"+"r"*200 if n==205 else "$ORIGIN/"+"r"*(n-8)
                name=f"{label}-{n}-{'rpath' if force else 'runpath'}"
                d=corpus/name;d.mkdir()
                shutil.copy2(src,d/"input");(d/"path").write_text(path)
                if force:(d/"force").touch()
                out=d/"edited";shutil.copy2(src,out)
                proc=run(native,"--print-rpath",*(["--force-rpath"] if force else []),"--set-rpath",path,out,check=False)
                assert proc.stdout==b"\n"
                exp=label!="pair-both" and (label!="pair-version" or n==205)
                assert (proc.returncode==0)==exp
                assert sha(src)==sha(out) if not exp else run(native,"--print-rpath",out).stdout==path.encode()+b"\n"
                old=run(src).stdout.decode().strip();new=run(out).stdout.decode().strip()
                assert old==new
                data[name]={"input":sha(src),"output":sha(out),"status":proc.returncode,"retained_program":new,"stderr":proc.stderr.decode().strip()}
    run(h["SDK"]/"lean","-DwarningAsError=true",m["pred"],env=m["library"](native)|{"CASES":str(corpus)})
    for d in corpus.iterdir():
        offer,refusal=d/"offer",d/"refusal";case=data[d.name]
        assert not (offer.exists() and refusal.exists())
        if offer.exists():assert sha(offer)==case["output"] and case["status"]==0
        if refusal.exists():assert case["status"]==1
        if d.name.startswith("exact"):assert offer.exists()
        case.update(offer=offer.exists(),refusal=refusal.exists(),projections=(d/"readers").read_text())
    return {"native":sha(native),"cases":data}
if __name__=="__main__":
    with TemporaryDirectory(prefix="patchelf-split-projected-") as w:
        print(json.dumps(check(Path(sys.argv[1]).resolve(),Path(sys.argv[2]).resolve(),Path(w)),indent=2))
