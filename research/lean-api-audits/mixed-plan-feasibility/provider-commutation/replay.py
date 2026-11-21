"""Replay against the pinned Lean SDK and matching 60b7 lower."""
from pathlib import Path
import hashlib, json, os, shutil, subprocess, sys, tempfile
here = Path(__file__).resolve().parent
sdk, lower = [Path(p).resolve() for p in sys.argv[1:]]
ledger = json.loads((here / "bindings.json").read_text())
with tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp)
    env = {**os.environ, "PATH": str(sdk) + ":" + os.environ["PATH"],
           "LEAN_PATH": str(root) + ":" + str(lower)}
    for mod, rec in ledger.items():
        base = lower / mod.replace(".", "/")
        for ext, h in {".lean": rec["source"], ".olean": rec["artifact"],
                       **rec["facets"]}.items():
            assert hashlib.sha256(Path(str(base)+ext).read_bytes()).hexdigest() == h, (mod, ext)
        deps = subprocess.check_output([sdk/"lean","--deps",str(base)+".lean"],cwd=lower,env=env,text=True)
        hits = {p.relative_to(lower).with_suffix("").as_posix().replace("/",".")
                for p in map(Path,deps.splitlines()) if p.is_relative_to(lower)}
        assert hits == rec["direct"].keys(), (mod, hits)
        assert all(ledger[k]["artifact"] == h for k,h in rec["direct"].items())
    for name in ("ProviderCommute", "Cases"):
        shutil.copyfile(here/(name+".lean"),root/(name+".lean"))
        subprocess.run([sdk/"lean","-DwarningAsError=true","-o",name+".olean",name+".lean"],
                       cwd=root,env=env,check=True)
    subprocess.run([sdk/"leanchecker","ProviderCommute"],cwd=root,env=env,check=True)
    print(f"PASS {len(ledger)} lower modules, nine controls, ProviderCommute kernel")
