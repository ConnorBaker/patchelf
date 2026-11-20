"""Audit linked native product against a verified base and original compiler input paths."""
import argparse, hashlib, json, subprocess
from functools import cache
from pathlib import Path

parser = argparse.ArgumentParser()
for arg in ("base", "base-receipt", "final", "frozen", "log", "prior", "prior-log"):
    parser.add_argument("--"+arg, type=Path, required=True)
parser.add_argument("--expected", required=True)
a=parser.parse_args()
prior = a.prior.resolve()
base, final = a.base.resolve(), a.final.resolve()
@cache
def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
def git(p,*args):
    return subprocess.check_output(["git","-C",p,*args])
def stage(root, revision):
    assert git(root,"rev-parse","HEAD").decode().strip()==revision
    sources = {}
    for name in git(root,"ls-files","-z","--","*.lean","*.c","*.h","lean-toolchain","lake-manifest.json").decode().split("\0"):
        if not name: continue
        path=root/name
        assert git(root,"show",revision+":lean/"+name)==path.read_bytes(),name
        sources[name]=sha(path)
    setups = {s["name"]:s for p in (root/".lake/build/ir").rglob("*.setup.json") for s in [json.loads(p.read_bytes())]}
    return sources,setups

def facet(root, name, suffix):
    home = root/(".lake/build/ir" if suffix.startswith(".c") else ".lake/build/lib/lean")
    return home/Path(name.replace(".","/")+suffix)
def imported(root, module, path):
    home=root/(".lake/packages/Cli/.lake/build/lib/lean" if module.startswith("Cli.") else ".lake/build/lib/lean")
    return home/Path(*module.split(".")[:-1])/path.name
base_receipt=json.loads(a.base_receipt.read_bytes())
old, priors=stage(base,base_receipt["source"])
assert sha(base/".lake/build/bin/patchelf")==base_receipt.get("native",base_receipt.get("binary"))
cur,setups=stage(final,a.expected)
assert set(priors) <= set(setups)
seeds={name[:-5].replace("/",".") for name in cur if name.endswith(".lean") and cur[name]!=old.get(name)}
fresh={module for module,setup in setups.items() if module in seeds or seeds.intersection(setup["importArts"])}
prior_revision=git(prior,"rev-parse","HEAD").decode().strip()
prior_sources,prior_setups=stage(prior,prior_revision)
log=a.prior_log.read_text()+"\n"+a.log.read_text();assert "Build completed successfully" in log
edges=[];products=[];unavailable={}
for module,setup in sorted(setups.items()):
    assert module.replace(".","/")+".lean" in cur, module
    if module in fresh:
        assert "Built "+module+" (" in log, module
    else:
        assert module in priors
    for ext in (".olean",".olean.server",".olean.private",".ir",".ilean",".c",".c.o.export",".c.o.noexport"):
        path=facet(final,module,ext)
        if not path.is_file():
            unavailable.setdefault(ext,[]).append(module)
            assert not facet(base,module,ext).exists() or module in fresh
            continue
        if module not in fresh:
            assert sha(path)==sha(facet(base,module,ext)),(module,ext)
        products.append((module,ext,sha(path)))
    for dep, names in setup["importArts"].items():
        for name in names:
            original=Path(name)
            resolved=imported(final,dep,original)
            assert sha(original)==sha(resolved),(module,dep,name)
            if module in fresh:
                if original != resolved:
                    assert original==imported(prior,dep,original),(module,dep)
                    assert setup==prior_setups[module]
                    src_name=module.replace(".","/")+".lean"
                    assert prior_sources[src_name]==cur[src_name],module
                    for suffix in (".olean",".olean.server",".olean.private",".ir",".ilean",".c",".c.o.export",".c.o.noexport"):
                        curr=facet(final,module,suffix)
                        if curr.exists():assert sha(curr)==sha(facet(prior,module,suffix)),(module,suffix)
            else: assert sha(original)==sha(imported(base,dep,original)),(module,dep)
            edges.append((module,dep,original.name,sha(resolved)))
for name in ["ffi/posix.c","lakefile.lean","lake-manifest.json","lean-toolchain"]:
    assert old[name]==cur[name]
static = Path(".lake/build/lib/libpatchelf_posix.a")
assert sha(base/static)==sha(final/static)
binary = sha(final/".lake/build/bin/patchelf")
assert binary==sha(a.frozen) and "Built patchelf:exe" in log
digest=lambda value:hashlib.sha256(json.dumps(value,sort_keys=True).encode()).hexdigest()
print(json.dumps(dict(source=a.expected,intermediateSource=prior_revision,intermediateLog=sha(a.prior_log),finalBuildLog=sha(a.log),base=base_receipt["source"],baseReceipt=sha(a.base_receipt),inputs=len(cur),
    originalSourcesDigest=digest(cur),setups=len(setups),originalModuleSeeds=sorted(seeds),fresh=sorted(fresh),
    inherited=len(setups)-len(fresh),bindings=len(edges),bindingDigest=digest(edges),productFacets=len(products),
    productDigest=digest(products),unavailableCompilerFacets=unavailable, unchangedFFI=sha(final/static),
    support={k:cur[k] for k in ["ffi/posix.c","lakefile.lean","lake-manifest.json","lean-toolchain"]},
    native=binary,configuredExternalDependencies=["Cli", "pinned Lean SDK"]),indent=2,sort_keys=True))
