"""Kernel-check the prefix resource law and compare it with actual allocations on both schedules."""
import json
import os
from pathlib import Path
import runpy
import shutil
import struct
import subprocess
import tempfile

here = Path(__file__).resolve().parent
linked = runpy.run_path(str(here/"linked-pages.py"))
h, helpers = linked["h"], linked["helpers"]


def check(work, fixtures, release, modules):
    baseline = json.loads((here/"linked-pages.json").read_text())
    assert linked["moved"].sha(release) == baseline["corrected"]
    prefix = work/"prefix"
    shutil.copytree(fixtures/"installed",prefix,ignore=shutil.ignore_patterns("bin"))
    (prefix/"bin").mkdir()
    for name in ["vexe.map","compress-client.c"]:
        shutil.copyfile(fixtures/name,work/name)
    src,gap,size = linked["subject"](work,"zlib-placed",0x220ff0)
    assert gap==944 and size==448
    paired = runpy.run_path(str(here/"prefix-reader.py"))["check"](work,fixtures,release,src,linked["prior"],helpers)
    assert paired == baseline["subjects"]["zlib-placed"]["0x220ff0"]["section_reader"]
    env = h["env"] | {"LEAN_PATH":os.pathsep.join(map(str,[work,modules,
        h["source"]["ROOT"]/"editor/proofs/.lake/packages/batteries/.lake/build/lib/lean"]))}
    shutil.copyfile(here/"FreePrefix.lean",work/"FreePrefix.lean")
    def run(*cmd):
        return subprocess.run(cmd,cwd=work,env=env,text=True,check=True,stdout=subprocess.PIPE).stdout
    run("lean","-DwarningAsError=true","-o","FreePrefix.olean","FreePrefix.lean")
    run("leanchecker","--fresh","FreePrefix")
    files = [prefix/"bin"/("zlib-"+name+suffix) for suffix in ["","path0","flag0"] for name in ["control","enrolled"]]
    # Linux AArch64 still runs the original when only the physical LOAD address changes.
    data = bytearray(files[0].read_bytes())
    ph,_,rows,_ = helpers["directory"](data)
    i, = [i for i,p in rows if p[0]==1 and p[2]==4080]
    struct.pack_into("<Q",data,ph+i*56+24,0)
    altered = prefix/"bin"/"zlib-physical"
    altered.write_bytes(data)
    altered.chmod(0o755)
    assert linked["moved"].run(altered,env=linked["moved"].FIXED|{"LD_LIBRARY_PATH":str(prefix/"old")}).stdout == b"42 1.3 relocated package\n"
    got = run("lean","--run","FreePrefix.lean",*files,altered).splitlines()
    assert got == ["(3616, 464, true, true, some 3616)"]*2 + [
        "(3136, 480, true, true, some 3136)","(3136, 480, false, false, none)"]*2 + ["(3616, 464, true, false, none)"],got
    for file,row in zip([*files,altered],got,strict=True):
        print(file.name,row)


if __name__=="__main__":
    with tempfile.TemporaryDirectory(prefix="patchelf-aligned-prefix-") as tmp:
        work=Path(tmp)
        fixtures=work/"fixtures"
        fixtures.mkdir()
        helpers["prepare"](fixtures)
        release=h["native"](work/"release",False)
        check(work,fixtures,release,release.parents[3]/".lake/build/lib/lean")
