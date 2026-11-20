"""Build only the search probe against this exact already-built Lake project."""
import argparse
import json
import os
from pathlib import Path
import shlex
import subprocess
import tempfile

p = argparse.ArgumentParser(description=__doc__)
for key in ("project","sdk","out"):
    p.add_argument("--"+key, required=True, type=Path)
a = p.parse_args()
project = a.project.resolve()
tool = a.sdk.resolve()/"bin"
output = a.out.resolve()
output.parent.mkdir(parents=True,exist_ok=True)
source = Path(__file__).with_name("Probe.lean").resolve()
env = dict(os.environ,LEAN_PATH=os.pathsep.join(str(project/rel) for rel in
           (".lake/build/lib/lean",".lake/packages/Cli/.lake/build/lib/lean")))
with tempfile.TemporaryDirectory(dir=output.parent) as tmp:
    root = Path(tmp)
    c, obj = root/"Probe.c", root/"Probe.o"
    subprocess.run([tool/"lean","-DwarningAsError=true","-c",c,source.name],check=True,cwd=source.parent,env=env)
    subprocess.run([tool/"leanc","-O3","-c","-o",obj,c],check=True)
    trace=json.loads((project/".lake/build/bin/patchelf.trace").read_text())
    cmd=shlex.split(trace["log"][0]["message"].removeprefix(".> "))
    cmd[cmd.index("-o")+1]=str(output)
    index,=[i for i,x in enumerate(cmd) if x.endswith("/Patchelf/Main.c.o.export")]
    cmd[index]=str(obj)
    subprocess.run(cmd,cwd=project,check=True)
