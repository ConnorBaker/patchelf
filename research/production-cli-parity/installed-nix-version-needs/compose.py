"""Exercise a real versioned dependency substitution and RUNPATH edit together and in sequence."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

p=argparse.ArgumentParser(description=__doc__)
p.add_argument("editor",type=Path)
p.add_argument("output",type=Path)
a=p.parse_args()
a.output.mkdir(exist_ok=False)
here=Path(__file__).resolve().parent
suite=json.loads(gzip.decompress((here/"requests.json.gz").read_bytes()))
old="libstdc++.so.6"
alias="relocated-cxx-runtime.so.6"
rows=[]
for target in ("cli","lib"):
    config=suite["sources"][target]
    src=Path(config["path"])
    assert hashlib.sha256(src.read_bytes()).hexdigest()==config["sha256"]
    provider=Path(config["provider"])
    original_path=config["declared"]["path"]
    cxx,=[Path(d)/old for d in original_path.split(":") if (Path(d)/old).is_file()]
    request=suite["results"][target+"-cpp-fitting"]["request"]
    edit=["--set-rpath",request]
    rename=["--replace-needed",old,alias]
    for policy,steps in [("rename",[rename]),("combined",[rename+edit]),("set_then_rename",[edit,rename]),("rename_then_set",[rename,edit])]:
        d=a.output.resolve()/(target+"-"+policy)
        d.mkdir()
        (d/"providers").mkdir()
        (d/"providers"/provider.name).symlink_to(provider)
        (d/alias).symlink_to(cxx)
        file=src
        statuses=[]
        for i,step in enumerate(steps):
            out=d/("stage-"+str(i)+"-"+src.name)
            run=subprocess.run([a.editor,*step,"--output",out,file],capture_output=True,timeout=180)
            statuses.append([run.returncode,run.stderr.decode(errors="replace")])
            if run.returncode: break
            file=out
        row=dict(target=target,policy=policy,commands=statuses)
        if all(status==0 for status,_ in statuses):
            env=dict(os.environ,LD_LIBRARY_PATH=str(d),LD_DEBUG="libs,versions",NIX_USER_CONF_FILES="/dev/null",NIX_CONF_DIR=str(d/"empty-conf"))
            for k in ("LD_PRELOAD","LD_AUDIT","NIX_REMOTE","NIX_CONFIG"):env.pop(k,None)
            if target=="lib":env["LD_PRELOAD"]=str(file)
            exe=file if target=="cli" else Path(suite["sources"]["cli"]["path"])
            r=subprocess.run([exe,"--extra-experimental-features","nix-command","--offline","--store","dummy://","store","info","--json"],env=env,capture_output=True,timeout=60)
            dynamic=subprocess.check_output(["readelf","-Wd",file],text=True)
            needed=re.findall(r"\(NEEDED\).*?\[(.*?)\]",dynamic)
            version=subprocess.run(["readelf","-WV",file],capture_output=True,text=True)
            names=re.findall(r"File: (\S+)\s+Cnt:",version.stdout)
            errors=r.stderr.decode(errors="replace").splitlines()
            row.update(sha=hashlib.sha256(file.read_bytes()).hexdigest(),client=r.returncode,
                       stdout=r.stdout.decode(errors="replace"),needed_alias=alias in needed and old not in needed,
                       version_files=names,version_warnings=version.stderr.splitlines()[:3],
                       origin_init=any("calling init: "+str(d/"providers"/provider.name) in s for s in errors),
                       alias_versions=any("checking for version" in s and str(d/alias) in s for s in errors))
        rows.append(row)
print(json.dumps({"editor":hashlib.sha256(a.editor.read_bytes()).hexdigest(),"runs":rows},indent=2))
