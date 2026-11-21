"""Rebuild the source-qualified ELF contract against the actual 9c1 product."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
public = here.parent
repo = next(p for p in here.parents if (p / ".git").exists())
cli = argparse.ArgumentParser(description=__doc__)
cli.add_argument("--sdk", type=Path, required=True)
base = cli.add_mutually_exclusive_group(required=True)
base.add_argument("--selected", type=Path, help="existing source-bound selected-outer 9c1 src/lib")
base.add_argument("--base", type=Path, help="original 678 compiler prefix to prepare selected 9c1")
targets=cli.add_mutually_exclusive_group()
targets.add_argument("--both",action="store_true",help="rebind the two-mode result to the prepared F400 product")
targets.add_argument("--retag",action="store_true",help="rebind to the 799 mode setter using the cold 35d product")
targets.add_argument("--adjacent",action="store_true",help="rebind the same endpoint to the cold 35d product")
cli.add_argument("--record", action="store_true")
args = cli.parse_args()
sdk = args.sdk.resolve() / "bin"
sha = lambda b: hashlib.sha256(b).hexdigest()
read = lambda p: json.loads(gzip.decompress(p.read_bytes()))
manifest = read(here / "source-map.json.gz")
product = read(public / "selected-outer/product-bindings.json.gz")["modules"]
record_dir=here
product_rev="9c1ae41a"
source_dir="src"
if args.adjacent or args.retag or args.both:
    if args.selected is None: cli.error("--adjacent requires the cold 35d --selected prefix")
    record_dir=here/"adjacent"
    product_rev="35d369e22877e6c61dda5a81c084cc1c35c75ad2"
    source_dir="lean"
    cold=read(repo/"research/production-cli-parity/mips-runtime-debug/active-debug-add/adjacent/fresh-product.json.gz")
    product={n:{"artifactSHA256":cold[n]["olean"]} for n in product}
    if args.retag or args.both:
        record_dir=here/"mode-retag"
        import runpy
        retag_product=runpy.run_path(record_dir/"product.py")
        product_rev=retag_product["rev"]
        changes=json.loads((record_dir/"changes.json").read_text())
        if args.both:
            record_dir=here/"both-modes"
            product_rev="f400bea0a4eff246562695bfc26b4ea419da0b17"
            current=read(record_dir/"product.json.gz")
            product={n:{"artifactSHA256":row["facets"][".olean"]} for n,row in current.items()}
receipts = json.loads((public.parent / "version-forward/rel-demand/controls.json").read_text())
def blob(rev, name):
    return subprocess.check_output(["git", "-C", repo, "show", f"{rev}:{name}"])

with tempfile.TemporaryDirectory(prefix="mips-selected-meaning-") as temp:
    stage = Path(temp)
    if args.selected:
        selected = args.selected.resolve()
    else:
        selected = stage / "product"
        selected.mkdir()
        driver = selected / "build-selected.py"
        shutil.copyfile(public / "selected-outer" / driver.name, driver)
        subprocess.run([sys.executable, driver, "--repo", repo, "--base", args.base.resolve(), "--sdk-bin", sdk], check=True)
    if args.retag:
        base_product=selected
        selected=stage/"product799"
        product=retag_product["prepare"](base_product,selected,sdk,cold,blob,product)
    lib = selected / "lib"
    env = dict(os.environ, PATH=str(sdk)+":"+os.environ["PATH"], LEAN_PATH=str(stage)+":"+str(lib))
    def run(*cmd, **options):
        return subprocess.run(cmd, cwd=stage, env=env, check=True, **options)
    def capture(*cmd):
        return run(*cmd, text=True, capture_output=True).stdout
    def receipt(file, data):
        payload = (json.dumps(data, indent=2) + "\n").encode()
        if file.endswith(".gz"):
            payload = gzip.compress(payload, mtime=0)
        if args.record:
            (record_dir/file).write_bytes(payload)
        else:
            assert (record_dir/file).read_bytes()==payload,file
    product_sources = {}
    for n, info in product.items():
        rel = Path(*n.split("."))
        src = selected/source_dir/rel.with_suffix(".lean")
        obj = lib/rel.with_suffix(".olean")
        assert sha(src.read_bytes())==sha(blob(product_rev,"lean/"+str(rel.with_suffix(".lean")))),n
        assert sha(obj.read_bytes())==info["artifactSHA256"],n
        if args.both:
            assert sha(src.read_bytes())==current[n]["source"]
            for ext,digest in current[n]["facets"].items():
                assert sha(obj.with_suffix(ext).read_bytes())==digest,(n,ext)
        if args.adjacent:
            assert src.read_bytes()==blob("1c4cea1f9","lean/"+str(rel.with_suffix(".lean"))),n
        product_sources[n] = src
    # Recover the historical emitter with separate names; no selected source or
    # product artifact is overwritten. All product readers use the selected binding.
    placement = Path("lean/Patchelf/Elf/ClassPlacement.lean")
    (stage/placement).parent.mkdir(parents=True)
    (stage/placement).write_bytes(blob("67896975",placement))
    run("git","apply","--include="+str(placement),public.parent/"allocator.patch")
    body = (stage/placement).read_text()
    def cut(start,stop):
        return body[body.index(start):body.index(stop,body.index(start))]
    body = cut("abbrev PutField","/-- Append a live row")+cut("def movedFields","/-- The existing path entrypoint")
    import re
    for old,new in [("transportOwners","archivedTransportOwners"),("makeRoom","archivedMakeRoom"),
                    ("insertDynamicString","archivedInsertion")]:
        body = re.sub(r"\b"+old+r"\b",new,body)
    (stage/"ProductCompat.lean").write_text("import Patchelf.Elf.ClassPlacement\nnamespace Patchelf.Elf.ClassView\n"+
                                          body+"end Patchelf.Elf.ClassView\n")
    run(sys.executable,public.parent/"reuse.py")
    for n,info in manifest.items():
        if "path" in info:
            data = (repo/info["path"]).read_bytes()
            if "original" in info:
                assert sha(data)==info["original"],n
            (stage/(n+".lean")).write_bytes(data)
    run("patch","-s","-p1",input=gzip.decompress((here/"research.patch.gz").read_bytes()))
    if args.retag or args.both:
        retag_dir=here/"mode-retag"
        run("patch","-s","-p1",input=(retag_dir/"dispatch.patch").read_bytes())
        shutil.copyfile(here/"row-index/IndexedRow.lean",stage/"IndexedRow.lean")
        shutil.copyfile(retag_dir/"FreshRefs.lean",stage/"FreshRefs.lean")
        manifest.update(changes)
    if args.both:
        updates=json.loads((record_dir/"changes.json").read_text())
        for n,r in updates.items():
            if "from" in r:
                (stage/(n+".lean")).write_bytes(blob(r["from"]["commit"],r["from"]["path"]))
            if r.get("file"):
                shutil.copyfile(record_dir/r["file"],stage/(n+".lean"))
        run("patch","-s","-p1",input=gzip.decompress((record_dir/"mode.patch.gz").read_bytes()))
        manifest.update(updates)
    ledger = {}
    def build(n):
        if n in ledger:return
        is_product = n in product_sources
        src = product_sources[n] if is_product else stage/(n+".lean")
        if not is_product:
            assert sha(src.read_bytes())==manifest[n]["source"],n
            for dep in manifest[n]["imports"]:build(dep)
        deps={}
        for line in capture("lean","--deps",src).splitlines():
            path=Path(line)
            if path.is_relative_to(sdk.parent):continue
            owner=lib if path.is_relative_to(lib) else stage
            dep=".".join(path.relative_to(owner).with_suffix("").parts)
            build(dep)
            deps[dep]=sha(path.read_bytes())
            assert deps[dep]==ledger[dep]["artifact"],(n,dep)
        if is_product and args.both:
            assert deps==current[n]["direct"],n
        if not is_product:
            assert set(deps)==set(manifest[n]["imports"]),n
            run("lean","-DwarningAsError=true","-o",n+".olean",src)
        obj=lib/Path(*n.split(".")).with_suffix(".olean") if is_product else stage/(n+".olean")
        ledger[n]=dict(source=sha(src.read_bytes()),artifact=sha(obj.read_bytes()),direct=deps,physical=len(src.read_text().splitlines()))
    roots=["PublicFile","MeaningCases","RelFileCases","FileCases","Fixtures"]
    if args.both: roots+=["PublicModeCases","OriginalModeGrid"]
    for n in roots:build(n)
    receipt("bindings.json.gz",ledger)
    for n in ["PublicFile","SelectedEq","MeaningCases"]+(["OriginalModeGrid"] if args.both else []):run("leanchecker",n)
    def cost(name):
        reached=set()
        def visit(n):
            if n not in reached:
                reached.add(n)
                for dep in ledger[n]["direct"]:visit(dep)
        visit(name)
        return [len(reached),sum(ledger[n]["physical"] for n in reached),sum(len(ledger[n]["direct"]) for n in reached)]
    receipt("cost.json",{n:cost(n) for n in ["Patchelf.Elf.ClassPathSlot","ProductCompat","SelectedEq","CheckedCaller","PublicFile","MeaningCases"]})
    occupied=gzip.decompress(blob("8d7683ef2f9375d7602b9f435108fb4ffeab51ae","research/production-cli-parity/mips-runtime-debug/selected-name-rights/fixtures/occupied-needed.elf.gz"))
    assert occupied[2008]==1
    original=stage/"provider.elf"
    original.write_bytes(gzip.decompress(blob("471decca","research/production-cli-parity/foreign-official-mips-pages/version-filename-origin/libfoo.gz")))
    run("lean","--run","Fixtures.lean",original)
    request=stage/"request";request.write_bytes(b"$ORIGIN/libss")
    readings={}
    for n in ["prepared","occupied","ordinal-2","ordinal-9"]:
        src=stage/("provider.elf."+n)
        if n.startswith("ordinal"):
            data=bytearray((stage/"provider.elf.prepared").read_bytes());struct.pack_into("<I",data,0x4c4,256*int(n[8:])+3)
            src.write_bytes(data)
        dst=stage/"out"
        log=capture("lean","--run","RelFileCases.lean",src,request,dst).strip()
        obs=[sha(src.read_bytes()),sha(dst.read_bytes()),log]
        assert obs==receipts[n][:2]+[receipts[n][-1]],n
        readings[n]=obs
    for n,index,digest in [("free",65612,"962978aaf2e3f8ce4933496695da84d450a5096bec0140efb29278b250188e8b"),
                            ("occupied",131148,"e6db2213de160b8b5b6d1dc2bc7be509deb7d5e60445c403c19f2900b4306b50")]:
        src=stage/(n+".elf")
        src.write_bytes(occupied[:2008]+bytes([int(n=="occupied")])+occupied[2009:])
        log=capture("lean","--run","FileCases.lean",src,"main",n).strip()
        obs=[sha(src.read_bytes()),[sha((stage/(n+"."+v)).read_bytes()) for v in ["normal","X","Y"]],log]
        assert obs==receipts["executable-"+n],n
        readings["executable-"+n]=obs
        alt=stage/"alternative"
        log=capture("lean","--run","MeaningCases.lean",src,alt).strip()
        target=(stage/(n+".X")).read_bytes()
        assert sha(alt.read_bytes())==digest and [i for i,(a,b) in enumerate(zip(target,alt.read_bytes(),strict=True)) if a!=b]==[index]
        readings["alternative-"+n]=[index,digest,log]
    receipt("outputs.json",readings)
    if args.retag:
        assert sha((record_dir/"ModeCases.lean").read_bytes())==json.loads((record_dir/"changes.json").read_text())["ModeCases"]["source"]
        receipt("visible-controls.json",runpy.run_path(record_dir/"controls.py")["compare"](record_dir,stage,env,stage))
    if args.both:
        record=runpy.run_path(record_dir/"original-modes.py")["run"](stage/"OriginalModeGrid.lean",stage,env,stage)
        receipt("original-modes.json",record)
        print("Both original tags and both requested modes verified on 32 files and 16 watched-object choices.",flush=True)
    print(f"PublicFile binds actual selected {product_rev[:8]}, all ten positive files, two identities, two comment alternatives and {4 if args.both else 3} kernels verified.",flush=True)
