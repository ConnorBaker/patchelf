"""Count the pinned Mathlib sources transitively imported by its List.Infix module."""
import json, re, subprocess, sys
from pathlib import Path
PIN='5e932f97dd25535344f80f9dd8da3aab83df0fe6'
def count(repo):
    git=lambda *cmd: subprocess.check_output(['git','-C',repo,*cmd])
    todo=['Mathlib.Data.List.Infix']; files={}; external=set()
    while todo:
        name=todo.pop()
        if name in files: continue
        text=git('show',PIN+':'+name.replace('.','/')+'.lean').decode()
        # Module imports precede this collection's declarations and module documentation.
        decl=text.split('/-!',1)[0]
        dependencies=re.findall(r'^(?:(?:public|private|meta) )*import (?:all )?([\w.]+)',decl,re.M)
        files[name]=len(text.splitlines())
        for dep in dependencies:
            if dep.startswith('Mathlib.'): todo.append(dep)
            else: external.add(dep)
    return dict(mathlibModules=len(files),mathlibPhysicalLines=sum(files.values()),externalImports=sorted(external))
if __name__=='__main__': print(json.dumps(count(Path(sys.argv[1])),indent=2))
