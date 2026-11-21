"""Re-elaborate the public join on its immutable eff95 parent. All temporary files are scoped."""
from pathlib import Path
from graphlib import TopologicalSorter
import argparse, gzip, hashlib, io, json, os, shutil, subprocess, tarfile, tempfile

HERE = Path(__file__).resolve().parent
PARENT = "44d528f0ca049d3f49264eb4a1fa79e02a5f8fb5"
PUBLIC = "research/lean-api-audits/mixed-plan-feasibility/version-slot-meaning/retry/source-public"
ARCHIVE = "research/production-cli-parity/runpath-runtime-refinement/shadow-provider/mapped-version-need/independent/versym-inputs.tar.gz"
PRODUCT = "14769ad578dd88b7143b82d3441b97bef8ce7b81"
MIXED = "Patchelf/Elf/MixedPathSpelling.lean"
NS = "Patchelf.Elf.NeededReplacement.SearchComparison"
digest = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()

def main():
    parser = argparse.ArgumentParser()
    for key in ("repo","sdk_bin","parent"): parser.add_argument(key,type=Path)
    args = parser.parse_args()
    lower, sdk = args.parent.resolve(), args.sdk_bin.resolve()
    def git(ref, name):
        return subprocess.check_output(["git","-C",args.repo.resolve(),"show",f"{ref}:{name}"])
    base = json.loads(gzip.decompress(git(PARENT,PUBLIC+"/selected.json.gz")))
    final = json.load(gzip.open(HERE/"joint-public.json.gz"))
    with tempfile.TemporaryDirectory() as scratch:
        root = Path(scratch)
        work, reference = root/"joined", root/"reference"
        work.mkdir(); reference.mkdir()
        def run(directory, cmd, *, overlay=None):
            env = dict(os.environ,PATH=str(sdk)+":"+os.environ["PATH"],LEAN_PATH=str(directory))
            if overlay: env["LEAN_PATH"] += ":"+str(overlay)
            return subprocess.check_output(cmd,cwd=directory,env=env,stderr=subprocess.STDOUT)
        def compile(directory,name,overlay=None):
            p=Path(*name.split("."))
            run(directory,["lean","-DwarningAsError=true","-o",p.with_suffix(".olean"),p.with_suffix(".lean")],overlay=overlay)
        for n,r in base.items():
            b=Path(*n.split("."))
            for suf,h in r["facets"].items():
                fi=b.with_suffix(suf); src=lower/fi
                assert digest(src)==h,(n,suf)
                if n in final:
                    (work/fi.parent).mkdir(exist_ok=True,parents=True)
                    shutil.copyfile(src,work/fi)
        (root/"version").write_bytes(git(PRODUCT,"version"))
        (work/MIXED).write_bytes(git(PRODUCT,"lean/"+MIXED))
        shutil.copyfile(HERE/"ExactPlan.lean",work/"ExactPlan.lean")
        run(work,["patch","--silent","-p1","-i",HERE/"ordinary.patch"])
        changed=set()
        for n in TopologicalSorter({n:r["deps"] for n,r in final.items()}).static_order():
            b=Path(*n.split(".")); r=final[n]
            assert digest(work/b.with_suffix(".lean"))==r["source"],n
            if r["source"]!=base[n]["source"] or any(a in changed for a in r["deps"]):
                compile(work,n);changed.add(n)
            assert all(digest(work/b.with_suffix(s))==h for s,h in r["facets"].items()),n
            deps=run(work,["lean","--deps",b.with_suffix(".lean")]).decode().splitlines()
            found={'.'.join(p.relative_to(work).with_suffix('').parts):digest(p) for p in map(Path,deps) if p.is_relative_to(work)}
            assert found==r["deps"],n
        for n in ["OriginalCommand","Patchelf.Main"]:run(work,["leanchecker",n])
        old=(lower/MIXED).read_text()
        pre=f"namespace {NS}\nopen ClassView StoredNeeded MappedRequirements\n"
        body=old[old.index("def mixedPathPlan"):old.index("end Patchelf.Elf.NeededReplacement")]
        historical="import Patchelf.Elf.MixedPathSpelling\n"+pre+body.replace("mixedPathSpelling","historicalSpelling").replace("mixedPathPlan","historical")+f"end {NS}\n"
        for d in [reference,work]:
            (d/"Historical.lean").write_text(historical);compile(d,"Historical",lower if d==reference else None)
        (reference/"Binding.lean").write_text(f"import Historical\nnamespace {NS}\ntheorem old_plan : @historical = @mixedPathPlan := rfl\ntheorem old_spelling : @historicalSpelling = @mixedPathSpelling := rfl\nend {NS}\n")
        compile(reference,"Binding",lower);run(reference,["leanchecker","Binding"],overlay=lower)
        plan=(lower/"PlanResources.lean").read_text()
        scan=plan[plan.index("def scan "):plan.index("theorem sufficient ")].replace("mixedPathPlan src text pairs s protect = (inputs src text pairs s protect","historical src text pairs s protect = (mixedPathChoices src text pairs s protect").replace("unfold mixedPathPlan inputs","unfold historical mixedPathChoices")
        tail=(HERE.parent/"Same.lean.in").read_text().replace("funext src text pairs s","funext src text pairs s protect").replace("#print axioms same","theorem same_spelling : @historicalSpelling = @mixedPathSpelling := by\n  unfold historicalSpelling mixedPathSpelling\n  rw [same]\n  rfl\n#print axioms same_spelling")
        (work/"Comparison.lean").write_text("import Historical\n"+pre+"abbrev Input := MixedPathChoices\n"+scan+tail)
        compile(work,"Comparison");run(work,["leanchecker","Comparison"])
        with tarfile.open(fileobj=io.BytesIO(git(PARENT,ARCHIVE))) as archive:one=archive.extractfile("one").read()
        seed=one.replace(b"$ORIGIN/a\0",b"$ORIGIN/b\0")
        for n,r in json.loads(git(PARENT,PUBLIC+"/fixtures.json")).items():
            data=bytearray(seed)
            for i,v in r["changes"].items():data[int(i)]=v
            (root/n).write_bytes(data);assert digest(root/n)==r["sha256"],n
        shutil.copyfile(HERE/"PublicationCases.lean",work/"PublicationCases.lean")
        result=run(work,["lean","-DwarningAsError=true","PublicationCases.lean"])
        # Lean prints the program's stderr directly; stdout is flushed after #eval.
        assert sorted(result.decode().splitlines())==sorted((HERE/"joint-cases.log").read_text().splitlines()),result
        for line in (HERE/"outputs.sha256").read_text().splitlines():
            h,n=line.split();assert digest(root/n)==h,n
        print(f"{len(final)} bound modules, {len(changed)} freshly compiled; both equivalences, ordinary flags and ten source checks passed")

if __name__=="__main__": main()
