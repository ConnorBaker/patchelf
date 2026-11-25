"""Read one additional flag assignment on the successful public SET output."""
import argparse
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent
helpers=runpy.run_path(str(HERE/"compare.py"))
p=helpers["p"]


def check(work,selected,candidate,legacy):
    package=work/"package"
    private=package/"private"
    private.mkdir(parents=True)
    src=work/"client"
    name=p["soname"]
    p["run"](selected,"--set-soname",name,"--output",private/name,
             p["support"]["installed"].PROVIDERS["lib"])
    shutil.copyfile(p["HERE"]/"client.c",work/"client.c")
    (work/"layout.ld").write_text("SECTIONS { .dynamic ALIGN(256) : { *(.dynamic) } } INSERT AFTER .fini_array;\n")
    p["run"]("cc","-no-pie","-fno-pie","-O0","-fuse-ld=bfd","-Wl,--spare-dynamic-tags=1",
             "-Wl,-T,layout.ld","client.c","-Lpackage/private","-l:"+name,"-o","client",cwd=work)
    staged=package/"path"
    p["run"](selected,*p["path"],"--output",staged,src)
    out=package/"phase-flag"
    editor=candidate.parents[3]
    deps=[editor/".lake/build/lib/lean",editor/"proofs/.lake/packages/batteries/.lake/build/lib/lean"]
    env=helpers["prior"]["k"]["d"]["ENV"]|{"LEAN_PATH":os.pathsep.join(map(str,deps)),
        "JOINT_STAGE":str(staged),"JOINT_PHASE_FLAG":str(out)}
    subprocess.run(["lean",HERE/"PhaseFlag.lean"],check=True,env=env)
    roles={"original":src,"set":staged,"one_more_flag":out}
    for label,exe in [("compound",candidate),("historical",legacy)]:
        roles[label]=package/label
        p["run"](exe,*p["path"],*p["flags"],"--output",roles[label],src)
    readings={}
    for role,path in roles.items():
        path.chmod(0o755)
        ph,rows=p["support"]["table"](path)
        ldpath=[p["support"]["libdir"]] if role!="original" else [private,p["support"]["libdir"]]
        proc=p["process"](path,ldpath)
        readings[role]={"file":p["sha"](path),"process":proc,"va":ph[3],"bytes":ph[5],
            "debug_slot":ph[3]+next(i for i,(t,_) in enumerate(rows) if t==21)*16+8,
            "runpath":p["run"](selected,"--print-rpath",path).stdout.decode(),
            "needed":p["run"](selected,"--print-needed",path).stdout.decode()}
    original=readings["original"]["debug_slot"]
    assert readings["compound"]["debug_slot"]==original,readings
    for role in ["set","one_more_flag","historical"]:
        assert readings[role]["debug_slot"]==original+16,readings
    assert len({r["needed"] for r in readings.values()})==1
    assert len({r["runpath"] for key,r in readings.items() if key!="original"})==1
    assert readings["one_more_flag"]["file"]==readings["historical"]["file"]
    assert "path=1/1" in readings["one_more_flag"]["process"] and "path=0/1" in readings["compound"]["process"]
    return readings


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output",type=Path)
    parser.add_argument("selected",type=Path)
    parser.add_argument("candidate",type=Path)
    parser.add_argument("legacy",type=Path)
    args=parser.parse_args()
    with TemporaryDirectory(prefix="patchelf-phase-observation-") as tmp:
        result=check(Path(tmp),*[p.resolve(strict=True) for p in [args.selected,args.candidate,args.legacy]])
        args.output.write_text(json.dumps(result,indent=2,sort_keys=True)+"\n")
