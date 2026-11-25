"""Kernel-check the existing public registry on a cold variant produced by build.py."""
import os
from pathlib import Path
import runpy
import subprocess
import sys

HERE = Path(__file__).resolve().parent
s = runpy.run_path(str(HERE/"build.py"))["source"]
editor = Path(sys.argv[1]).resolve(strict=True)
packages = editor/"proofs/.lake/packages"
packages.mkdir(parents=True,exist_ok=True)
batteries = packages/"batteries"
if not batteries.exists():
    subprocess.run(["git","clone","--quiet","--no-checkout","--local",
                    s["ROOT"]/"editor/proofs/.lake/packages/batteries",batteries],check=True)
    subprocess.run(["git","-C",batteries,"checkout","--quiet","4af7237d146261353907b06a01b6f3fc06cfa067"],check=True)
    subprocess.run(["git","-C",batteries,"remote","set-url","origin","https://github.com/leanprover-community/batteries"],check=True)
env = os.environ | {"PATH":str(s["h"]["SDK"])+":"+os.environ["PATH"]}
subprocess.run(["sh","proofs/check"],cwd=editor,env=env,check=True)
