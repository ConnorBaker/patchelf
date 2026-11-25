"""Prove equality of both callback realizations on every path, input and tag."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from build import HERE, ROLES, SDK


def check(editor, work):
    source=ROLES["materialize"](work)/"FirstRunpath.lean"
    expected=json.loads((HERE/"subject.json").read_text())["result_sources"][str(Path("Editor")/source.name)]
    assert hashlib.sha256(source.read_bytes()).hexdigest()==expected
    current=json.loads((HERE/"factored.json").read_text())["result_sources"]["Editor/FirstRunpath.lean"]
    assert hashlib.sha256((editor/"Editor/FirstRunpath.lean").read_bytes()).hexdigest()==current
    old=source.read_text().replace("import Editor.Dynamic","import Editor.FirstRunpath",1)
    old=old.replace("namespace FirstRunpath","namespace PreviousRole",1).replace("end FirstRunpath","end PreviousRole",1)
    script=work/"Bridge.lean"
    script.write_text(old+"\nnamespace CallbackSource\nopen Editor Header Dynamic\n"+(HERE/"bridge.in").read_text())
    env=os.environ | {"PATH":str(SDK)+":"+os.environ["PATH"], "LEAN_PATH":str(work)+":"+str(editor/".lake/build/lib/lean")}
    subprocess.run(["lean","-DwarningAsError=true","-o","Bridge.olean",script.name],cwd=work,env=env,check=True)
    subprocess.run(["leanchecker","--fresh","Bridge"],cwd=work,env=env,check=True)
    audit=work/"AuditBridge.lean"
    audit.write_text("import Bridge\n#print axioms CallbackSource.factor\n")
    result=subprocess.run(["lean",audit.name],cwd=work,env=env,text=True,capture_output=True,check=True)
    assert "[propext, Classical.choice, Quot.sound]" in result.stdout and "sorryAx" not in result.stdout
    return {"legacy_source":expected,"factored_source":current,"assembled_comparison":hashlib.sha256(script.read_bytes()).hexdigest(),
            "comparison_lines":len(script.read_bytes().splitlines()),"axioms":result.stdout.strip()}


if __name__=="__main__":
    with TemporaryDirectory(prefix="patchelf-two-role-bridge-") as temp:
        print(json.dumps(check(Path(sys.argv[1]).resolve(),Path(temp)),indent=2))
