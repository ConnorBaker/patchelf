"""Build the exact production reader slice and research caller without rebuilding patchelf."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

p=argparse.ArgumentParser(description=__doc__)
for k in ("lean","repo","out"):
    p.add_argument("--"+k,type=Path,required=True)
a=p.parse_args()
here=Path(__file__).resolve().parent
out=a.out.resolve();out.mkdir(parents=True,exist_ok=False)
sources=out/"src";sources.mkdir()
imports=out/"imports";imports.mkdir()
sha=lambda v:hashlib.sha256(v).hexdigest()
env={k:v for k,v in os.environ.items() if k in ["PATH","HOME","TMPDIR","LANG","LC_ALL"]}
env["LEAN_PATH"]=str(imports)
lean=[str(a.lean.resolve()),"-DwarningAsError=true","-DmaxHeartbeats=200000"]
version=subprocess.check_output([lean[0],"--version"],text=True).strip()
assert "f72c35" in version,version
ref="3b5f6f9a8e90e8e9bf6d3dba2d345f8d0210ab2f"
mods=["Patchelf.Elf."+s for s in ("Layout","Basic","ClassView","ClassPlacement")]+["StoredNeeded","StoredNeededMain"]
records={}
for name in mods:
    path=Path(*name.split(".")).with_suffix(".lean")
    contents=(subprocess.check_output(["git","-C",str(a.repo.resolve()),"show",ref+":lean/"+path.as_posix()])
              if name.startswith("Patchelf.") else (here/path).read_bytes())
    src=sources/path;src.parent.mkdir(parents=True,exist_ok=True);src.write_bytes(contents)
    dest=imports/path.with_suffix(".olean");dest.parent.mkdir(parents=True,exist_ok=True)
    result=subprocess.run([*lean,"-o",str(dest),str(path)],cwd=sources,env=env,text=True,capture_output=True)
    assert result.returncode==0 and "warning:" not in result.stdout+result.stderr,(name,result.stdout,result.stderr)
    row=dict(source_sha256=sha(contents),artifact_sha256=sha(dest.read_bytes()),physical=len(contents.splitlines()),
             nonblank=sum(bool(l.strip()) for l in contents.splitlines()))
    if not name.startswith("Patchelf."):
        audit=sources/"Audit.lean"
        audit.write_text('import Lean\nimport '+name+'''
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let some idx := env.getModuleIdx? `'''+name+''' | throwError "module missing"
  for (decl, _) in env.constants.toList do
    if env.getModuleIdxFor? decl == some idx then
      logInfo m!"OWNED {decl}"
      elabCommand (← `(#print axioms $(mkIdent decl)))
''')
        r=subprocess.run([*lean,str(audit)],cwd=sources,env=env,text=True,capture_output=True)
        assert r.returncode==0 and "warning:" not in r.stdout+r.stderr,(name,r.stdout,r.stderr)
        axioms={a.strip() for group in re.findall(r'depends on axioms: \[([^]]*)\]',r.stdout) for a in group.split(',')}
        assert axioms<={"propext","Quot.sound","Classical.choice"} and "OWNED " in r.stdout,(name,axioms)
        row.update(owned=r.stdout.count("OWNED "),axioms=sorted(axioms))
    records[name]=row
(out/"build.json").write_text(json.dumps(dict(lean=version,production=ref,modules=records),indent=2)+"\n")
print(imports)
