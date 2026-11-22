"""Recompile the trial on an authenticated 8ae flat module prefix in a new directory."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
PARENT = "8ae0f49457eca0a8121e565a5028b518fd33d7f7"


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    a = argparse.ArgumentParser(description=__doc__)
    for flag in ("repo", "parent", "destination", "sdk"):
        a.add_argument("--"+flag, type=Path, required=True)
    args=a.parse_args()
    work=args.destination.resolve()
    work.mkdir()  # This build exclusively owns a new private directory.
    lib=work/"lean"
    rows=json.loads(gzip.decompress((HERE/"flag-modules.json.gz").read_bytes()))
    for n,r in rows.items():
        p=Path(*n.split("."))
        dst=lib/p.with_suffix(".lean")
        dst.parent.mkdir(parents=True,exist_ok=True)
        if n.startswith("Patchelf"):
            dst.write_bytes(subprocess.check_output(["git","show",f"{PARENT}:lean/{p.with_suffix('.lean')}"], cwd=args.repo))
        else:
            shutil.copyfile(args.parent/p.with_suffix(".lean"),dst)
        for ext,h in r["parentFacets"].items():
            src=args.parent/p.with_suffix(ext)
            assert digest(src)==h,(n,ext,"parent")
            shutil.copyfile(src,lib/p.with_suffix(ext))
    (work/"version").write_bytes(subprocess.check_output(["git","show",PARENT+":version"],cwd=args.repo))
    subprocess.run(["patch","-p1","-i",HERE/"contextual-cache.patch"],cwd=work,check=True)
    env=dict(os.environ,LEAN_PATH=str(lib),PATH=str(args.sdk)+":"+os.environ["PATH"])
    done=set()
    changed=set()
    def build(n):
        p=Path(*n.split("."))
        f=lib/p.with_suffix(".lean")
        assert digest(f)==rows[n]["sourceSHA"],(n,"source")
        if n=="Patchelf.Elf.ClassCacheNotes" or set(rows[n]["dependencies"]) & changed:
            for ext in rows[n]["parentFacets"]:
                (lib/p.with_suffix(ext)).unlink()
            subprocess.run([args.sdk/"lean","-DwarningAsError=true","-DmaxHeartbeats=200000","-o",
                            f.with_suffix(".olean"),f],cwd=lib,env=env,check=True)
            return n
    while len(done)<len(rows):
        ready=[n for n in rows if n not in done and set(rows[n]["dependencies"])<=done]
        assert ready
        with ThreadPoolExecutor(4) as pool:
            changed.update(n for n in pool.map(build,ready) if n)
        done.update(ready)
    for n,r in rows.items():
        p=Path(*n.split("."))
        for ext,h in r["facets"].items():
            assert digest(lib/p.with_suffix(ext))==h,(n,ext,"trial")
    subprocess.run([args.sdk/"leanchecker","Patchelf.Elf.ClassCacheNotes"],cwd=lib,env=env,check=True)
    print(f"{len(changed)} recompiled in {len(rows)} bound modules")


if __name__ == "__main__":
    main()
