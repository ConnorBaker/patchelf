"""Reopen the exported version on an ordinary first SET and a separately linked hash collision."""
import json
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "package-binding"))
import compare
native = runpy.run_path(str(HERE.parent / "construction/replay.py"))


def fixtures(work, tool):
    ref = json.loads((HERE.parent / "construction/receipt.json").read_text())
    assert native["digest"](tool) == ref["candidate"]["sha256"]
    native["h"]["sources"](work)
    src, out = work / "vexe-lld", work / "edited"
    run = native["run"]
    run(tool,"--set-rpath",native["path"],"--output",out,src)
    assert [native["digest"](f) for f in (src,out)] == [ref["observations"][k] for k in ("sha256","edited_sha256")]
    out.chmod(0o755)
    sub = Path("scratch/verdef-relocate")
    m = work / sub / "vexe.map"
    old, alternate = "MYAPP_1.0", "MYC0P_1.0"
    m.write_text(m.read_text().replace(old, alternate))
    swap = sub / "vexe-lld"
    run("cc","-O0","-no-pie","-fno-pie","-fuse-ld=lld","-rdynamic","-Wl,--version-script="+str(sub/"vexe.map"),
        "-o",swap,sub/"vexe.c",cwd=work)
    control = work / swap
    monitor = native["PRIOR"].parent / "version-package/version-reader.c"
    probes = {}
    for want, absent in [(old,alternate),(alternate,old)]:
        proc = work / "probe.c"
        proc.write_text(monitor.read_text().replace(old,want).replace("MYAPP_2.0",absent))
        so = work / (want + ".so")
        run("cc","-Wall","-Wextra","-Werror","-shared","-fPIC",proc,"-o",so,"-ldl")
        for f,version in [(src,old),(out,old),(control,alternate)]:
            hit = run(f,env=native["fixed"] | {"LD_PRELOAD":str(so)},check=False)
            assert hit.returncode == (0 if want == version else 2)
            if want == version:
                assert (hit.stdout,hit.stderr) == (b"42",f"exported_api@{want}=42\n".encode())
            probes.setdefault(str(f.relative_to(work)), {})[want] = hit.returncode
    return [src,out,control], probes


def check(work, tool):
    files, probes = fixtures(work,tool)
    env, _ = compare.compile_reader(work)
    module = Path(shutil.copy(HERE/"Definition.lean",work))
    subprocess.run(["lean","-DwarningAsError=true","-o","Definition.olean",module.name],cwd=work,env=env,check=True)
    subprocess.run(["leanchecker","--fresh","Definition"],cwd=work,env=env,check=True,stdout=sys.stderr)
    values = subprocess.check_output(["lean","--run",module.name,*files],cwd=work,env=env,text=True).splitlines()
    return {"sha256":[native["digest"](f) for f in files], "observations":values, "dlvsym_probes":probes}


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="patchelf-export-version-") as tmp:
        work = Path(tmp)
        tool = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else native["build"](work)
        print(json.dumps(check(work,tool),indent=2))
