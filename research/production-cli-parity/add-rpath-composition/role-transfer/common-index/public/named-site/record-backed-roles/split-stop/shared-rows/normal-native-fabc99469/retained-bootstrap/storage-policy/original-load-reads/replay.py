"""Rebuild each research dependency from source on the authenticated generic Main; no editor build."""
import argparse
import gzip
import hashlib
import json
import os
import runpy
from pathlib import Path
import subprocess as sp
import tempfile

HERE = Path(__file__).resolve().parent
SOURCE = Path("/nix/store/nhphqkv18x8fpf3flz0bsm1h554pawn7-glibc-2.44-57/lib/ld-linux-aarch64.so.1")
SDK = Path.home()/".cache/patchelf-research/sdk-recovery-20261120/lean-4.29.1-linux_aarch64/bin"


def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("prefix", type=Path, help="compiled 2166b76fe structural comparator's normal 147 modules")
    parser.add_argument("--sdk", type=Path, default=SDK)
    parser.add_argument("--projected", action="store_true", help="also available as a distinct, weaker original-qualification comparator")
    parser.add_argument("--source", type=Path, default=SOURCE)
    args = parser.parse_args()
    sdk = args.sdk.resolve()
    base = args.prefix.resolve()
    stage = "projected" if args.projected else "structural"
    g = json.loads(gzip.decompress((HERE/(stage+"-bindings.json.gz")).read_bytes()))
    repo = sp.check_output(["git","rev-parse","--show-toplevel"],cwd=HERE,text=True).strip()
    normal = json.loads(gzip.decompress((HERE.parent/"bindings.json.gz").read_bytes()))
    assert set(normal) <= set(g)
    for n,item in normal.items():
        assert item["src"] == g[n]["src"] and item["facets"] == g[n]["facets"],n
        for suffix,h in item["facets"].items():
            assert digest(base/(n.replace(".","/")+suffix)) == h,(n,suffix)
    git = lambda blob: sp.check_output(["git","cat-file","blob",blob],cwd=repo)
    edits=json.loads((HERE/"lower-edits.json").read_text())
    product=(HERE.parent/"BootstrapPrefix.lean").read_text()
    assert hashlib.sha256(product.encode()).hexdigest()==normal["Patchelf.Elf.BootstrapPrefix"]["src"]
    def materialize(n,entry):
        if n in edits:
            recipe=edits[n]
            lines=git(recipe["base"]).splitlines(keepends=True)
            return b"".join(b"".join(lines[e[0]:e[1]]) if isinstance(e,list) else e.encode() for e in recipe["edits"])
        if n=="OriginalPlan":
            prefix=product[product.index("  let v ←",product.index("def insert")):product.index("  let mut out ←")]
            suffix=product[product.index("  let mut out ←"):product.index("def eligible")]
            return (HERE/"OriginalPlan.template").read_text().replace("-- @original-selection\n",prefix).replace("-- @original-guards-and-emission\n",suffix).encode()
        if n=="Right":
            guards=product[product.index("  let retained :="):product.index("  out ← transportOwners")]
            return (HERE/"Right.template").read_text().replace("-- @original-owner-guards\n",guards).encode()
        f=HERE/(n+".lean")
        return f.read_bytes() if f.is_file() else git(entry["blob"])
    with tempfile.TemporaryDirectory(prefix="elf-earlier-reads-") as tmp:
        d=Path(tmp)
        env=dict(os.environ,LEAN_PATH=str(d)+":"+str(base),PATH=str(sdk)+":"+os.defpath)
        def run(*cmd,check=True):
            result=sp.run(cmd,cwd=d,env=env,text=True,capture_output=True)
            if result.returncode and check:
                raise RuntimeError((cmd,result.returncode,result.stdout,result.stderr))
            return result
        def build(n):
            if n in built: return
            for dep in g[n]["imports"]:build(dep)
            src=d/(n+".lean")
            src.write_bytes(materialize(n,g[n]))
            if n=="FromOriginal" and not args.projected:
                run("patch","-s","-p0","-i",HERE/"structural.patch")
            assert digest(src)==g[n]["src"],n
            actual=[Path(l) for l in run(sdk/"lean","--deps",src.name).stdout.splitlines()]
            expected=[(base/(c.replace(".","/")+".olean") if c in normal else d/(c+".olean")) for c in g[n]["imports"]]
            assert {p.resolve() for p in expected}=={p.resolve() for p in actual if p.is_relative_to(base) or p.is_relative_to(d)},n
            run(sdk/"lean","-DwarningAsError=true","-o",n+".olean",src.name)
            for suffix,h in g[n]["facets"].items():
                assert digest(d/(n+suffix))==h,(n,suffix)
            built.add(n)
        built=set(normal)
        build("PackageCase")
        owned=sorted(built-set(normal))
        (d/"Audit.lean").write_text("import Patchelf.Main\nimport Anchored\nimport Lean\nopen Lean Elab Command\nrun_elab do\n"
          "  let e ← getEnv\n  let mut c := 0\n  for (n,_) in e.constants.toList do\n"
          "    let some i := e.getModuleIdxFor? n | continue\n"
          "    if ["+",".join("`"+x for x in owned)+"].contains e.header.moduleNames[i]! then\n"
          "      let a ← Lean.collectAxioms n\n      unless a.all ([``propext,``Classical.choice,``Quot.sound].contains ·) do throwError m!\"{n} {a}\"\n"
          "      c := c+1\n  logInfo m!\"standard {c}\"\n")
        print(run(sdk/"lean","-DwarningAsError=true","Audit.lean").stdout.strip(),flush=True)
        run(sdk/"leanchecker","--fresh","Anchored")
        original=args.source.resolve()
        assert digest(original)=="564e872167ba513129451a5b2d000fdd001c2db92cb9ddfd213473e2db5cc7e1"
        (d/"Run.lean").write_text("import Patchelf.Main\n")
        src=original
        for tag,arg,out,exp in [("one","$ORIGIN/../lib","first","b280fccf2514d42d90371d6f07fd6ed7d6d7221437e1b5b687b40b5a0406d241"),("repeat","$ORIGIN/plugins","repeat","a74e2f35a91e98b86f74a127cd10a637dfb5e74073ed7ab03de0addbb64f389f")]:
            run(sdk/"lean","--run","Run.lean","--add-rpath",arg,"--output",out,src)
            assert digest(d/out)==exp
            log=run(sdk/"lean","--run","PackageCase.lean",src,d/out,tag).stdout
            assert log==(HERE/(out+".log")).read_text()
            src=d/out
        if not args.projected:
            (d/"CellCase.lean").write_bytes((HERE/"CellCase.lean").read_bytes())
            print(run(sdk/"lean","-DwarningAsError=true","--run","CellCase.lean",original,"offered").stdout.strip())
            assert digest(d/"offered")==digest(d/"first")
            fixture=d/"aliases";fixture.mkdir()
            runpy.run_path(str(HERE.parent.parent/"load-routing"/"replay.py"))["fixtures"](fixture,original)
            oracle=json.loads((HERE/"observations.json").read_text())["inputs_outputs"]
            for raw,key in [("equal","equal-owner"),("unmoved","adjacent-control-one"),("unequal","alias-one")]:
                inp=fixture/raw;dst=d/"conditional-output";dst.write_bytes(b"sentinel")
                assert digest(inp)==oracle[key]
                output=run(sdk/"lean","--run","CellCase.lean",inp,dst).stdout.strip()
                if key=="alias-one":
                    assert output=="source refusal section symbol conflicts with original retained bytes" and dst.read_bytes()==b"sentinel"
                else:
                    assert "sparse routing agrees true, scalar rights accept false" in output and digest(dst)==oracle[key+".offered"]
        print(stage,len(owned),"source modules rebuilt; two ordinary command outputs and 30 original-root checks passed.")

if __name__=="__main__":main()
