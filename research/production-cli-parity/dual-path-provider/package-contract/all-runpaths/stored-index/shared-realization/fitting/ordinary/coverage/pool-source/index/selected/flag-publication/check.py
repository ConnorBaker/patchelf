#!/usr/bin/env python3
"""Parent --with-prefix hook. Rebuild the public wrapper and verify its full import cone."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ORDINARY = HERE.parents[4]
SOURCE_MODULES = ["OSPathFrame","PublicationProjection","OrdinaryPublication","OrderedPayload",
                  "MovingPayload","MovedPublish","DispatchMove","CapacityMiss","ClassMiss","PublishedMove","SourceRepair","CertifiedChoice","CheckPublished","AnyPreferred"]
HISTORICAL = "research/production-cli-parity/ordinary-print-rpath/joint-elected/ordered-os-payloads/evidence/slice-reuse/OSPathFrame.lean"

def sha(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()

def cone(roots, sdk, env):
    modules = {}
    def visit(name):
        if name in modules:
            return
        rel = Path(*name.split(".")).with_suffix(".lean")
        owner = next(p for p in roots if (p/rel).is_file())
        src = owner/rel
        direct = []
        for item in subprocess.check_output([sdk/"lean","--deps",rel],env=env,cwd=owner,text=True).splitlines():
            path = Path(item)
            if path.is_relative_to(sdk.parent):
                continue
            base = next(p for p in roots if path.is_relative_to(p) and
                        (p/path.relative_to(p).with_suffix(".lean")).is_file()
                        and "lib" not in path.relative_to(p).parts[:1])
            dep = path.relative_to(base).with_suffix("").as_posix().replace("/",".")
            assert path.is_file(),path
            direct.append(dep)
            visit(dep)
        facets = {ext:sha(src.with_suffix(ext)) for ext in (".olean",".ir",".olean.private",".olean.server")
                  if src.with_suffix(ext).is_file()}
        modules[name] = {"source":sha(src),"physical":len(src.read_bytes().splitlines()),"direct":direct,"facets":facets}
    visit("CheckPublished")
    visit("AnyPreferred")
    return modules

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("prefixes",nargs="*",type=Path)
    parser.add_argument("--fixture",type=Path,default=os.environ.get("PATCHELF_GROWING_FIXTURE"))
    parser.add_argument("--sdk",type=Path)
    parser.add_argument("--native",type=Path,default=os.environ.get("PATCHELF_GROWING_NATIVE"))
    opts = parser.parse_args()
    sdk = opts.sdk.resolve() if opts.sdk else Path(shutil.which("lean")).resolve().parent
    parents = [p.resolve() for p in opts.prefixes] or [Path(p).resolve() for p in os.environ["LEAN_PATH"].split(os.pathsep)]
    assert "version 4.29.1" in subprocess.check_output([sdk/"lean","--version"],text=True)
    expected = json.loads(gzip.decompress((HERE/"bindings.json.gz").read_bytes()))
    with tempfile.TemporaryDirectory(prefix="patchelf-growing-public-") as tmp:
        stage = Path(tmp)
        env = {**os.environ,"LEAN_PATH":os.pathsep.join(map(str,[stage,*parents])),
               "PATH":str(sdk)+os.pathsep+os.environ["PATH"]}
        for n in SOURCE_MODULES:
            src = stage/(n+".lean")
            if n=="OSPathFrame":
                src.write_bytes(subprocess.check_output(["git","show",f"3da3fe8c8:{HISTORICAL}"],cwd=HERE))
            elif n in ("PublicationProjection","OrdinaryPublication"):
                shutil.copyfile(ORDINARY/"publication"/src.name,src)
            else:
                shutil.copyfile(HERE/src.name,src)
            assert sha(src)==expected[n]["source"],n
            subprocess.run([sdk/"lean","-DwarningAsError=true","-o",src.with_suffix(".olean").name,src.name],cwd=stage,env=env,check=True)
        actual = cone([stage,*parents],sdk,env)
        assert actual.keys()==expected.keys()
        for name in actual:
            assert actual[name]==expected[name],name
        shutil.copyfile(HERE/"Audit.lean",stage/"Audit.lean")
        for n in SOURCE_MODULES:
            subprocess.run([sdk/"leanchecker",n],cwd=stage,env=env,check=True)
        audit = subprocess.check_output([sdk/"lean","-DwarningAsError=true","Audit.lean"],cwd=stage,env=env,text=True).strip()
        assert audit==json.loads((HERE/"results.json").read_text())["audit"]
        if opts.fixture:
            assert sha(opts.fixture)=="e7808cb1d5adf241cb251ac0cb0f3b4497f404880aca38338126d740e64d567f"
            out = stage/"reopened"
            subprocess.run([sdk/"lean","-DwarningAsError=true","--run","CheckPublished.lean",opts.fixture.resolve(),
                           "$ORIGIN/../lib",out],cwd=stage,env=env,check=True)
            assert sha(out)=="7cb3bc1b3985de149b016e8d6732fa12085b5ddd4c905a8439e820f6fe3362ee"
            def driver(*args):
                return subprocess.check_output([sdk/"lean","-DwarningAsError=true","--run","CheckPublished.lean",*args],
                                              cwd=stage,env=env,text=True)
            fallback = stage/"direct-fallback"
            driver("--fallback",opts.fixture.resolve(),"$ORIGIN/../lib",fallback)
            assert sha(fallback)==sha(out)
            assert driver("--class",opts.fixture.resolve()).splitlines()==[
                "$ORIGIN/../lib class refusal and no version repair proved","$ORIGIN/ expected changed singleton with unbounded spelling resources"]
            if opts.native:
                control=runpy.run_path(str(HERE/"replay.py"))
                assert sha(opts.native)==control["NATIVE"]
                zero,moved,earlier=[stage/n for n in ("zero","move","earlier")]
                zero.write_bytes(control["zero_comment"](opts.fixture.read_bytes()))
                driver(zero,"$ORIGIN/../lib",moved)
                subprocess.run([opts.native.resolve(),"--force-rpath","--set-rpath","$ORIGIN/../lib","--output",earlier,zero],check=True)
                assert sha(moved)=="8cb3d750ea312c67af29192790e960763d899c05a099efb98df9aeb47c9f81c4"
                assert sha(earlier)=="ee14b794cdb29b3ec25b41ad611f3f27bf194f2189c29de22c0d5b93949a00f5"
                assert driver("--compare",zero,earlier,moved).splitlines()==[
                    f"certified and selected {n} bytes" for n in (1130984,1103584)]
                def refusal(*args):
                    run = subprocess.run([sdk/"lean","-DwarningAsError=true","--run","CheckPublished.lean",*args],
                                         cwd=stage,env=env,text=True,capture_output=True)
                    assert run.returncode==1
                    return run.stderr

                for tag,rows,digest in [
                        ("cut",(3,4),"6d2457e05163344c195805b839b6444046ef97945300cc7ea201ac7727d0eb35"),
                        ("order",(0,1),"36ccd630cfc066a6cb928bf1ee54a70f312f719e26ca41033dc48d7b4605a1fa")]:
                    variant = stage/tag
                    variant.write_bytes(control["exchange_dynamic_rows"](earlier.read_bytes(),*rows))
                    assert sha(variant)==digest
                    def printed(option, data):
                        return subprocess.check_output([opts.native.resolve(),option,data])
                    assert printed("--print-rpath",variant)==printed("--print-rpath",earlier)
                    assert (printed("--print-needed",variant)==printed("--print-needed",earlier))==(tag=="cut")
                    if tag=="cut":
                        assert driver("--compare",zero,variant).strip()=="certified and selected 1130984 bytes"
                    else:
                        assert "requested path or retained symbol/string meaning changed" in refusal("--compare",zero,variant)
                for pos in (40,43,96):
                    source = stage/f"cell-{pos}"
                    source.write_bytes(control["with_os"](zero.read_bytes(),pos,1))
                    chosen = stage/f"choice-{pos}"
                    alternative = stage/f"mover-{pos}"
                    if pos==96:
                        assert "conflicting original assignments" in refusal("--fallback",source,"$ORIGIN/../lib",alternative)
                        assert not alternative.exists()
                    else:
                        driver("--fallback",source,"$ORIGIN/../lib",alternative)
                        expected = {40:"a2623160b4866425a23de82486a00da0737ce2f1ffd9d507c322c42b2ee0fbf8",
                                    43:"355965073155e0e904f63c1f455e2ab2452442a3eb0a9c104a385724d15268cd"}
                        assert sha(alternative)==expected[pos]
                    lines = driver("--priority",source,"$ORIGIN/../lib",chosen).splitlines()
                    current = stage/f"native-{pos}"
                    process = subprocess.run([opts.native.resolve(),"--force-rpath","--set-rpath","$ORIGIN/../lib",
                                             "--output",current,source],capture_output=True)
                    assert lines[0]==("earlier candidate declined" if pos==40 else "earlier candidate certified")
                    if pos==40:
                        assert process.returncode==1 and not current.exists()
                        assert sha(chosen)=="a2623160b4866425a23de82486a00da0737ce2f1ffd9d507c322c42b2ee0fbf8"
                    else:
                        assert process.returncode==0 and sha(chosen)==sha(current)
        print(audit)

if __name__=="__main__":
    main()
