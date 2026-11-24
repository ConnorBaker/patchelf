"""Compare the direct executable with a verbatim reconstruction of the staged caller."""
from hashlib import sha256
import os
from pathlib import Path
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
root = Path(subprocess.check_output(['git', '-C', here, 'rev-parse', '--show-toplevel'], text=True).strip())
staged = subprocess.check_output(['git', '-C', root, 'show', '6e2c9c9f8:editor/Editor/Dynamic.lean'], text=True)
checked = Path(sys.argv[1]).resolve()
assert sha256(staged.encode()).hexdigest() == 'e2a477f01f5b4640c2b80f75a73c661f4522256e0eacaefa33d5fd2705f8ed86'
assert sha256((checked/'Editor/Dynamic.lean').read_bytes()).hexdigest() == 'e2971decf0c7487cf078541b8c6743cfc257da7a1b87420092d8a36349da224c'

def section(source, start, end):
    return source[source.index(start):source.index(end, source.index(start))]

body = section(staged, 'private def prependBody ', 'private def Image.keptOperands')
body = body.replace('private def prependBody', 'private def previous').replace('v.has ', 'Image.has v ')
for field in ('dynamic', 'ps', 'active', 'pool', 'strtab', 'load'):
    body = body.replace('v.'+field, '(Image.'+field+' v)')
prior_proof = subprocess.check_output([
    'git', '-C', root, 'show', 'b802a4291:'+str((here.parent/'Room.lean.in').relative_to(root))], text=True)
count = section(prior_proof, 'private theorem counted', 'set_option maxHeartbeats')
calls = section(staged, 'def prependChecked ', 'theorem prepend_reads')
calls = calls.replace('def prependChecked', 'private def formerChecked').replace('prependChecked src','formerChecked src')
calls = calls.replace('def prependNames', 'private def formerNames').replace('prependBody v','previous v')
for var in ('v','fresh'):
    for field in ('references','keptOperands'):
        calls = calls.replace(var+'.'+field, '(Image.'+field+' '+var+')')
first = section(staged, 'def insertNameChecked ', 'theorem insertName_reads')
first = first.replace('def insertNameChecked', 'private def formerInsertChecked').replace('prependChecked src','formerChecked src')
first = first.replace('def insertName ', 'private def formerInsert ').replace('insertNameChecked src','formerInsertChecked src')
source = (here/'Comparison.lean.in').read_text().replace('-- PREVIOUS BODY AND COUNT',body+count)
source = source.replace('-- PREVIOUS CHECKED',calls).replace('-- PREVIOUS FIRST',first)
with tempfile.TemporaryDirectory(prefix='patchelf-stopped-proof-') as tmp:
    work = Path(tmp)
    (work/'Comparison.lean').write_text(source)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, (
        work, checked/'.lake/build/lib/lean',root/'editor/proofs/.lake/packages/batteries/.lake/build/lib/lean'))))
    subprocess.run(['lean','-DwarningAsError=true','-o','Comparison.olean','Comparison.lean'],cwd=work,env=env,check=True)
    subprocess.run(['leanchecker','--fresh','Comparison'],cwd=work,env=env,check=True)
