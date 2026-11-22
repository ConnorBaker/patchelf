"""Replay the selected and candidate ordinary CLI with a verified, flat selected Lean prefix."""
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

HERE = Path(__file__).resolve().parent
REPO = next(p for p in HERE.parents if (p / ".git").exists())
PLACEMENT = HERE.parent.parent / "moved-versions" / "after-clean" / "placement"
PIN = "6873e3f040aa5ef8ba8137538be337e4e7ffcfdc"
BASE = "d90c3369ad462f0039e070e06f583b048013151c24dee11e5adab1298004593c"
SENTINEL = b"existing destination"


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run(working, prefix, sdk, baseline, installed, cases):
    ledger = PLACEMENT / "native-70ce8a2c5" / "main.json.gz"
    frozen = json.loads(gzip.decompress((HERE / "bindings.json.gz").read_bytes()))
    assert sha(ledger) == frozen["parentLedgerSHA"] and sha(baseline) == BASE
    modules = json.loads(gzip.decompress(ledger.read_bytes()))["modules"]
    trial = working / "lean"
    for name, info in modules.items():
        rel = Path(*name.split("."))
        (trial / rel.parent).mkdir(parents=True, exist_ok=True)
        for ext, expected in {".lean": info["sourceSHA"], **info["facets"]}.items():
            source = (prefix / rel).with_suffix(ext)
            assert sha(source) == expected, source
            target = (trial / rel).with_suffix(ext)
            if name not in frozen["changed"]:
                target.symlink_to(source)
            elif ext == ".lean":
                data = subprocess.check_output(["git", "-C", REPO, "show", f"{PIN}:lean/{rel}.lean"])
                target.write_bytes(data)
    (working / "version").write_bytes(subprocess.check_output(["git", "-C", REPO, "show", f"{PIN}:version"]))
    env = os.environ | {"LEAN_PATH": str(trial), "LC_ALL": "C", "PATH": f"{sdk}:{os.environ['PATH']}"}
    for name in ["Patchelf.CLI.Flags", "Patchelf.Main"]:
        setup = modules[name]["setup"].copy()
        path = Path(*name.split("."))
        setup["importArts"] = {
            dep: [str((trial / Path(*dep.split("."))).with_suffix("." + x.rsplit(dep.split(".")[-1] + ".", 1)[1]))
                  for x in files] for dep, files in setup["importArts"].items()}
        config = working / (name + ".json")
        config.write_text(json.dumps(setup))
        subprocess.run([sdk/"lean","--setup",config,"-DwarningAsError=true","-o",path.with_suffix(".olean"),
                        path.with_suffix(".lean")], cwd=trial,env=env,check=True)
        for ext, expected in frozen["changed"][name]["facets"].items():
            assert sha((trial/path).with_suffix(ext)) == expected, (name,ext)
    shutil.copyfile(HERE/"Chosen.lean", trial/"Chosen.lean")
    subprocess.run([sdk/"lean","-DwarningAsError=true","-o","Chosen.olean","Chosen.lean"],cwd=trial,env=env,check=True)
    assert sha(trial/"Chosen.olean")==frozen["kernel"]["Chosen"]
    subprocess.run([sdk/"leanchecker","Chosen"], cwd=trial,env=env,check=True)
    (trial/"Process.lean").write_text("import Patchelf.Main\n")
    selected = json.loads((HERE/"cases.json").read_text())
    # Reuse the selected suite's machine-checked source mutation definitions.
    import runpy
    controls = runpy.run_path(str(HERE.parent/"replay.py"))
    original = installed.read_bytes()
    assert hashlib.sha256(original).hexdigest() == controls["SOURCE"]
    clean = controls["zero_comment"](original)
    plain = gzip.decompress((PLACEMENT.parent/"one-import"/"plain.so.gz").read_bytes())
    moved = bytearray(plain); assert moved[3952] == 24; moved[3952] = 228
    tight = bytearray(original); struct.pack_into("<QQ",tight,0xff480,0x6ffffff0,0xf0068); tight[999555] = 0xa5
    images = {"40": controls["with_os"](clean,40,1),"43": controls["with_os"](clean,43,1),
              "96": controls["with_os"](clean,96,1),"both": controls["with_os"](clean,40,57),
              "original": original,"adaptive": moved,"plain": plain,"tight": tight}
    images.update({k: images["40"] for k in ("keep","default","io","chmod")})
    images["full"] = images["43"]
    for case in cases or images:
        src = working/(case+".so"); src.write_bytes(images[case])
        for engine, command in [("old",[baseline]), ("final",[sdk/"lean","--run",trial/"Process.lean"])]:
            facts = selected[case][engine]
            dest = working/(case+"-"+engine+".out")
            trace = working/(case+"-"+engine+".trace")
            runtime = env.copy()
            if case == "io":
                dest.mkdir()
            elif case == "chmod":
                shim = working/("shim-"+engine); shim.mkdir()
                log = shim/"attempts"
                tool = shim/"chmod"
                tool.write_text(f'#!/bin/sh\necho attempt >> "{log}"\necho denied-test-chmod >&2\nexit 19\n')
                tool.chmod(0o755); runtime["PATH"]=f"{shim}:{runtime['PATH']}"
            else:
                dest.write_bytes(SENTINEL);dest.chmod(0o640)
            if case == "full":
                limit = ("import os,resource,signal,sys;resource.setrlimit(resource.RLIMIT_FSIZE,(8192,8192));"
                         "signal.signal(signal.SIGXFSZ,signal.SIG_IGN);os.execv(sys.argv[1],sys.argv[1:])")
                command = [sys.executable,"-c",limit,*command]
            if case in ("full","io","chmod"):
                command = ["strace","-f","-qy","-e","trace=openat,execve,write","-o",trace,*command]
            args = [*([] if case=="default" else ["--force-rpath"]),
                    *(["--no-clobber-old-sections"] if case=="keep" else []),
                    "--set-rpath","$ORIGIN/../lib","--output",dest,src]
            r=subprocess.run(command+args,env=runtime,capture_output=True,text=True,timeout=360)
            output = sha(dest) if dest.is_file() else "directory" if dest.is_dir() else "absent"
            assert (r.returncode,output,sha(src)) == (facts["rc"],facts["out"],facts["original"]), case
            assert r.stdout == facts["stdout"] and r.stderr.replace(str(dest),"DEST")==facts["err"], (case,r.stderr)
            if case in ("full","io","chmod"):
                lines=trace.read_text().splitlines()
                assert sum("openat(" in x and "O_WRONLY" in x and str(dest) in x for x in lines)==facts["destinationOpenAttempts"]
                if case=="full":
                    assert any("write(" in x and str(dest) in x and "= -1 EFBIG" in x for x in lines)
                if case=="chmod":
                    assert (len(log.read_text().splitlines()) if log.exists() else 0)==facts["chmodAttempts"]
            if case not in ("io","chmod"):
                assert dest.stat().st_size==facts["size"] and dest.stat().st_mode & 0o777 == int(facts["mode"],8)
            print(case,engine,r.returncode,output,flush=True)
        if case=="plain":
            inner = working/"plain-inner"
            subprocess.run([sdk/"lean","--run",HERE/"Inner.lean",src,inner], env=env, check=True)
            assert sha(inner)=="f71330e7b86a02e6c666f96123eca37fd027b76604f200ffa076a2624c01fd43"
            assert sha(inner)!=sha(dest)


if __name__ == "__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for key in ["prefix","sdk-bin","selected-native","installed"]:
        p.add_argument("--"+key,type=lambda s: Path(s).resolve(),required=True)
    p.add_argument("cases",nargs="*")
    a=p.parse_args()
    with tempfile.TemporaryDirectory(prefix="verified-path-prepare-") as d:
        run(Path(d),a.prefix,a.sdk_bin,a.selected_native,a.installed,a.cases)
