"""Recheck original-source mode eligibility and compare the literal ordinary commands."""
import argparse, gzip, hashlib, json, os, shutil, struct, subprocess as sp, tempfile
from pathlib import Path
from prefix import baseline, digest, materialize, pin

here = Path(__file__).resolve().parent
repo = Path(sp.check_output(["git","rev-parse","--show-toplevel"],cwd=here,text=True).strip())
rights = Path("research/production-cli-parity/installed-nix-version-needs/cache-bearing-original/original-command/read-sharing/two-modes/original-imports/indexed-projections/ordered-note/full-fitting/fitting-rights")
canonical = here.parents[3]/"ordinary-comparison/corpus/new-spelling/public-source/executed/Canonical.lean"
rootpin = "2c54e73a95d1a5b3fbb1abb3f6e0f5807e683107"
ap=argparse.ArgumentParser(description=__doc__)
ap.add_argument("--sdk",type=Path,required=True)
ap.add_argument("--lower",type=Path,help="borrow the shared prefix with its ../bindings.json full fresh compiler receipt")
ap.add_argument("--cli",type=Path,default=repo/"lean/.lake/packages/Cli")
ap.add_argument("--bash",type=Path,required=True)
ap.add_argument("--native",type=Path,required=True,help="the verified executable or .zst")
ap.add_argument("--reference",type=Path,required=True)
ap.add_argument("--report",type=Path)
a=ap.parse_args()
sdk=a.sdk.resolve()
assert "version 4.29.1," in sp.check_output([sdk/"lean","--version"],text=True)

def source(commit,p):
    return sp.check_output(["git","-C",repo,"show",commit+":"+str(p)])

def upper_sources(work):
    for name in ["FitEligibility","FitSourceIngress","Probe"]:
        shutil.copyfile(here/(name+".lean"),work/(name+".lean"))
    # Recover the already-proved role-view projection with its only required bind destructor.
    prev = "3f760529bec505eba6987273fba25f376010b159"
    role=source(prev,rights/"SourceRoleView.lean").decode()
    loop=source(prev,rights/"LoopRights.lean").decode()
    step=loop[loop.index("theorem stepOk"):loop.index("/--")]
    (work/"SourceRoleView.lean").write_text(role.replace("import ScheduleRights","import Patchelf.Elf.PathSymbolNames")
            .replace("namespace FitRights\n","namespace FitRights\n"+step))
    (work/"Canonical.lean").write_bytes(source("d3b3d3bcc",canonical.relative_to(repo)))
    patch=source(rootpin,(here.parent/"coordinates.patch").relative_to(repo))
    sp.run(["patch","-s","-p1"],cwd=work,input=patch[patch.index(b"--- a/Canonical.lean"):],check=True)

def verify_lower(lib,records,sdk_env):
    historical=json.loads(gzip.decompress(source(rootpin,baseline)))
    assert set(records)==set(historical)
    assert (lib.parent/"version").read_bytes()==source(pin,"version")
    for n,r in records.items():
        p=lib/Path(*n.split(".")).with_suffix(".lean")
        assert r["source"]==historical[n]["source"]==digest(p)
        assert set(r["direct"])==set(historical[n]["direct"])
        for ext,v in r["facets"].items():
            assert digest(p.with_suffix(ext))==v,(n,ext)
        deps=sp.check_output([sdk/"lean","--deps",p],env=sdk_env,text=True).splitlines()
        edges={".".join(d.relative_to(lib).with_suffix("").parts):digest(d)
               for d in map(Path,deps) if d.is_relative_to(lib)}
        assert edges==r["direct"],n
        assert all(records[k]["facets"][".olean"]==v for k,v in edges.items()),n

with tempfile.TemporaryDirectory(prefix="mode-eligibility-") as tmp:
    base=Path(tmp); w=base/"research";w.mkdir()
    if a.lower:
        lib=a.lower.resolve()
        records=json.loads((lib.parent/"bindings.json").read_bytes())
        assert records==json.loads(gzip.decompress((here/"product-bindings.json.gz").read_bytes()))
    else:
        lib=base/"lib";records=materialize(repo,sdk,lib,a.cli.resolve())
    env=os.environ | {"PATH":str(sdk)+":"+os.environ["PATH"],"LEAN_PATH":str(lib)}
    verify_lower(lib,records,env)
    upper_sources(w);env["LEAN_PATH"]=str(w)+":"+str(lib)
    for n in ["Canonical","SourceRoleView","FitEligibility","FitSourceIngress","Probe"]:
        f=w/(n+".lean")
        sp.run([sdk/"lean","-DwarningAsError=true","-o",n+".olean",f],cwd=w,env=env,check=True)
        sp.run([sdk/"leanchecker",n],cwd=w,env=env,check=True)
        deps=sp.check_output([sdk/"lean","--deps",f],cwd=w,env=env,text=True).splitlines()
        direct={".".join(d.relative_to(root).with_suffix("").parts):digest(d)
                for d in map(Path,deps) for root in [w,lib] if d.is_relative_to(root)}
        assert all(records[k]["facets"][".olean"]==v for k,v in direct.items())
        records[n]=dict(source=digest(f),facets={".olean":digest(f.with_suffix(".olean"))},
            physical=len(f.read_bytes().splitlines()),direct=direct)
    audit="""import Probe
import Lean
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let mut count := 0
  for (decl,_) in env.constants.toList do
    let some idx := env.getModuleIdxFor? decl | continue
    let owner := env.header.moduleNames[idx.toNat]!
    if ["Canonical","SourceRoleView","FitEligibility","FitSourceIngress","Probe"].contains owner.toString then
      let axioms ← collectAxioms decl
      if axioms.any (fun n => ![\u0060propext,\u0060Classical.choice,\u0060Quot.sound].contains n) then
        throwError "unexpected axiom for {decl}: {axioms}"
      count := count+1
  logInfo m!"audited {count} owned declarations"
"""
    (w/"Audit.lean").write_text(audit)
    ax=sp.check_output([sdk/"lean","-DwarningAsError=true","Audit.lean"],cwd=w,env=env,text=True).strip()
    def cost(key):
        seen=set()
        def visit(n):
            if n in seen:return
            seen.add(n)
            for k in records[n]["direct"]:visit(k)
        visit(key)
        return dict(modules=len(seen),physical=sum(records[k]["physical"] for k in seen),
            edges=sum(len(records[k]["direct"]) for k in seen))
    original=a.bash.resolve()
    assert digest(original)=="7645d8a9d01ee94760f41a829ed77efd1fc248ad8ce55c5f4cc326761710d519"
    old=original.read_bytes();tail=w/"trailer";tail.write_bytes(old+b"Z")
    oldtext=old[98436:98497].decode()
    assert old[98497]==0 and len(oldtext)==61
    native=a.native.resolve()
    if native.suffix==".zst":
        n=w/"selected"
        with n.open("wb") as f:sp.run(["zstd","-qdc",native],stdout=f,check=True)
        n.chmod(0o700);native=n
    reference=a.reference.resolve()
    assert digest(native)=="24c5d45c323c4708c37ae4f0d29211352d25c00e5406c436d95a7b0a8ee3e768"
    assert digest(reference)=="48efde6a0b19fe6d6f371f770f2a67323b5c656fdb0cc93ea1217b3903ab4261"
    rows=[]
    for src,text,mode,result,identity,canonical_fit,stored,ret,expected in [
        (original,"$ORIGIN/../lib","force","eligible",False,True,True,False,"dca3b4cc230c49e5d4554878ae26955794772363e3dc6507ec4eae79af65b7fc"),
        (original,"$ORIGIN/../lib","run","eligible",False,True,True,False,"08eed4a95a2592e9c1c3752cd21abd4116a45f3453c3f9781a00d93c397b5ce3"),
        (tail,"$ORIGIN/../lib","force","trailer beyond owned bytes",False,True,False,False,"6f7be49d03aca51342c258dfc92cb4bdb659d1b7a707a1a9eb01a4026bba6026"),
        (tail,"$ORIGIN/../lib","run","trailer beyond owned bytes",False,True,False,False,"6236e486ba2957da7b8d20f6fdbd5fdb409bd58650754d30511411328920d95f"),
        (tail,oldtext,"run","linked role already satisfies request or is missing",True,False,True,True,"58c6a53cfa654e95f1461962eeb4a87ae041417569cd760d95f3e39f327a9cba")]:
        sha=digest(src);flags=(["--force-rpath"] if mode=="force" else [])+["--set-rpath",text]
        differs=(src==tail and mode=="run" and text=="$ORIGIN/../lib")
        ablate=[w/"candidate",w/"whole-restore",w/"body-restore"] if differs else []
        probe=sp.check_output([sdk/"lean","--run",w/"Probe.lean",src,text,mode,*ablate],env=env,cwd=w,text=True)
        tf=lambda x:str(x).lower()
        assert probe.splitlines()==[f"{result}; owned=1178480; size={src.stat().st_size}; identity={tf(identity)}; canonical={tf(canonical_fit)}",
                 f"stored={tf(stored)}; identity_bytes={tf(ret)}"],probe
        out=[]
        for label,editor in [("selected",native),("upstream",reference)]:
            dest=w/("dest-"+label);dest.unlink(missing_ok=True)
            q=sp.run([editor,*flags,"--output",dest,src],capture_output=True,check=True)
            assert q.stdout==q.stderr==b"" and digest(src)==sha
            upstream="a7cf5b11af4063647106fc4d02b7a567549904a7bc417dc6d1ccf503e359d0bd" if differs else expected
            assert digest(dest)==(expected if label=="selected" else upstream)
            assert src!=tail or dest.read_bytes()[-1:]==b"Z"
            out.append(dest.read_bytes())
        delta=[i for i,(x,y) in enumerate(zip(*out,strict=True)) if x!=y]
        assert delta==([1177936,1177937] if differs else [])
        def capacity(data):
            h=struct.unpack_from("<Q",data,40)[0]
            width,n=struct.unpack_from("<HH",data,58)
            dynamic,=[pos for pos in range(h,h+width*n,width) if struct.unpack_from("<I",data,pos+4)[0]==6]
            return struct.unpack_from("<Q",data,dynamic+32)[0]
        assert [capacity(x) for x in out]==([496,560] if differs else [560,560])
        consumers={}
        if differs:
            pre,post=w/"dest-selected",w/"dest-upstream"
            table=sp.check_output(["readelf","-W","-d",pre])
            assert table==sp.check_output(["readelf","-W","-d",post]) and b"contains 31 entries" in table
            for dest,data in zip([pre,post],out,strict=True):
                ph=struct.unpack_from("<Q",data,32)[0]
                width,n=struct.unpack_from("<HH",data,54)
                dyn,=[pos for pos in range(ph,ph+width*n,width) if struct.unpack_from("<I",data,pos)[0]==2]
                start=struct.unpack_from("<Q",data,dyn+8)[0]
                extent=struct.unpack_from("<Q",data,dyn+32)[0]
                assert extent==560 and data[start+480:start+560]==bytes(80)
                # Both arrays retain the same 31 active rows through DT_NULL and four
                # more zero rows physically. A linked-section capacity reader differs.
                result=sp.run([dest,"--noprofile","--norc","-c",'echo "$BASH_VERSION $((6*7))"'],
                    cwd="/",env={"LD_LIBRARY_PATH":oldtext,"PATH":"/usr/bin:/bin","LC_ALL":"C"},capture_output=True,check=True)
                assert (result.stdout,result.stderr)==(b"5.3.20(1)-release 42\n",b"")
            whole,whole_restore,body_restore=[p.read_bytes() for p in ablate]
            assert whole==out[1]==body_restore and whole_restore==whole+b"Z"
            consumers=dict(restore_candidate=digest(ablate[0]),restore_whole=digest(ablate[1]),
                restore_body=digest(ablate[2]),whole_size=len(whole),restore_whole_size=len(whole_restore),
                active_rows_including_null=31,declared_extra_zero_rows=[0,4],
                program_bytes=560,bash_stdout="5.3.20(1)-release 42",ld_library_path=oldtext)
        rows.append(dict(source=sha,arguments=flags,probe=probe.splitlines(),consumers=consumers,selected_output=expected,
            upstream_output=upstream,output_size=len(out[0]),different_offsets=delta,
            dynamic_section_bytes=[capacity(x) for x in out]))
    report=dict(product=pin,version=digest(lib.parent/"version"),axioms=ax,probe=cost("Probe"),
                theorem=cost("FitSourceIngress"),cases=rows,upper={n:records[n] for n in ["Canonical","SourceRoleView","FitEligibility","FitSourceIngress","Probe"]})
    if a.report:a.report.write_text(json.dumps(report,indent=2)+"\n")
    print(json.dumps({k:report[k] for k in ["axioms","probe","theorem","cases"]},indent=2))
