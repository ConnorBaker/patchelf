"""Compile the literal public-command reverse on a source-matched product tier."""
import argparse, os, shutil, subprocess
from pathlib import Path

order = ["ArgSyntax", "I386Roles", "PathlessAppend", "GroupDispatch", "OperandLaw", "ParsedGroup", "ParsedSecond", "GroupOrder",
         "I386Order", "I386Class", "I386Publish", "LiteralRun", "LiteralDashMode",
         "OrderMain", "AbiCompact", "AbiLiteralChars", "I386Process"]
def build(sdk, tiers, sources, dest, extra):
    env = {**os.environ, "PATH": str(sdk/"bin") + os.pathsep + os.environ["PATH"],
           "LEAN_PATH": os.pathsep.join(map(str, [dest,*tiers]))}
    for name in order + extra:
        f=name+".lean"
        if sources!=dest: shutil.copyfile(sources/f,dest/f)
        with (dest/(name+".log")).open("w") as log:
            subprocess.run(["lean","-s","131072","-DwarningAsError=true","-o",name+".olean",f],
                           cwd=dest, env=env, stdout=log, stderr=subprocess.STDOUT,check=True)
    return env

if __name__ == "__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--sdk",type=Path,required=True)
    p.add_argument("--sources",type=Path,required=True)
    p.add_argument("--dest",type=Path,required=True)
    p.add_argument("tiers",type=Path,nargs="+")
    a=p.parse_args()
    a.dest.mkdir(exist_ok=True)
    env=build(a.sdk.resolve(),[x.resolve() for x in a.tiers],a.sources.resolve(),a.dest.resolve(),[])
    subprocess.run(["leanchecker","I386Process"],env=env,cwd=a.dest,check=True)
