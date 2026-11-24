"""Check the selected writer against the exact historical declaration bodies."""
from pathlib import Path
import hashlib
import os
import shutil
import subprocess
import sys
import tempfile

here=Path(__file__).resolve().parent
root=here.parents[8]
editor=Path(sys.argv[1]).resolve()
reference='6658adc34985872dab13803bcabe5ce8b6845590'
old=subprocess.check_output(['git','-C',root,'show',reference+':editor/Editor/Dynamic.lean'],text=True)
assert hashlib.sha256((editor/'Editor/Dynamic.lean').read_bytes()).hexdigest()=='e2a477f01f5b4640c2b80f75a73c661f4522256e0eacaefa33d5fd2705f8ed86'
move=old[old.index('private def moveTable '):old.index('def updateFlags ')]
body=old[old.index('private def prependBody '):old.index('private def Image.keptOperands')]
for field in ('dynamic','ps','ss','metadata','active','pool','strtab','load'):
    move=move.replace('v.'+field,'(Image.'+field+' v)')
    body=body.replace('v.'+field,'(Image.'+field+' v)')
move=move.replace('v.placementReads src','Image.placementReads v src').replace('v.has 21','Image.has v 21')
body=body.replace('v.has ','Image.has v ')
move=move.replace('private def moveTable ','private def previousMove ')
body=body.replace('private def prependBody ','private def previousBody ').replace('moveTable v src','previousMove v src')
template=(here/'Room.lean.in').read_text()
with tempfile.TemporaryDirectory() as tmp:
    work=Path(tmp)
    shutil.copy(here.parent/'Prefix.lean',work)
    shutil.copy(here/'NameRow.lean',work)
    (work/'Room.lean').write_text(template.replace('-- Original writers',move+body))
    names=['nameAtCut','sameMove','roomSame']
    if 'theorem rowsMove ' in template: names.append('rowsMove')
    (work/'AuditPacked.lean').write_text('import NameRow\nimport Room\n'+''.join(
        '#print axioms Editor.Dynamic.'+n+'\n' for n in names))
    env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[work,editor/'.lake/build/lib/lean',
        editor/'proofs/.lake/packages/batteries/.lake/build/lib/lean'])))
    for module in ['Prefix','NameRow','Room','AuditPacked']:
        subprocess.run(['lean','-DwarningAsError=true','-o',module+'.olean',module+'.lean'],cwd=work,env=env,check=True)
    subprocess.run(['leanchecker','--fresh','AuditPacked'],cwd=work,env=env,check=True)
