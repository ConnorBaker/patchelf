"""Rebuild the private construction, source qualifier and exact type comparison on a built editor."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

here=Path(__file__).resolve().parent
kept=here.parent
first=kept.parent
compact=first.parents[1]
editor=Path(sys.argv[1]).resolve()
result=json.loads((here/'results.json').read_bytes())
def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
assert digest(editor/'.lake/build/bin/patchelf')==result['native']
assert digest(editor/'Editor/ResolutionNote.lean')==result['writer']
assert subprocess.check_output(['lean','--version'],text=True).strip()==result['sdk']

def frozen_comparator(old_meta, old_file, migrated):
    before=old_file[old_file.index('def firstBuild'):old_file.index('  return (by')]
    after=migrated[migrated.index('def firstBuild'):migrated.index('  return (by')]
    assert before==after
    calc=old_meta[old_meta.index('def layouts'):old_meta.index('def spansOf')].replace('def layouts','private def priorLayouts',1)
    program=migrated[migrated.index('def firstBuild'):migrated.index('end Joint')].replace('def firstBuild','private def priorFirst',1).replace('layouts','priorLayouts')
    return """import PackageFirst
open Editor Header Dynamic ResolutionNote WindowFile
open private Editor.ResolutionNote.insert from Editor.ResolutionNote
namespace Joint
open private nonempty5 from PackageFirst
""" + calc + """theorem numericLayouts : priorLayouts = layouts := rfl
""" + program + """theorem equalCandidates (src desc : ByteArray) : priorFirst src desc = firstBuild src desc := rfl
end Joint
#print axioms Joint.numericLayouts
#print axioms Joint.equalCandidates
"""

mods='ReadWindows Scope Gate Keep OriginalPlace Backing Source Win Projection Windows ReadNote Metadata PackageFirst FileFirst Flagged Prior'.split()
affine=first/'affine-resource'
with tempfile.TemporaryDirectory(prefix='patchelf-kept-comparison-') as tmp:
    work=Path(tmp)
    env=os.environ.copy()
    env['LEAN_PATH']=os.pathsep.join(map(str,(work,editor/'.lake/build/lib/lean',
        editor/'proofs/.lake/build/lib/lean',editor/'proofs/.lake/packages/batteries/.lake/build/lib/lean')))
    def run(*args):
        subprocess.run(args,cwd=work,env=env,check=True)
    for name in mods[:-1]:
        target=work/(name+'.lean')
        locations=[here/target.name,kept/target.name,affine/target.name,compact/'strict-shorter'/target.name,
                   compact/'armhf-interpreter-prefix/projected'/target.name]
        shutil.copyfile(next(p for p in locations if p.exists()),target)
        if name=='OriginalPlace':
            run('patch','--batch','-p0','-i',affine/'packed.patch')
        if name=='Metadata':
            run('patch','--batch','-p1','-i',here/'source.patch')
    (work/'Prior.lean').write_text(frozen_comparator((affine/'Metadata.lean').read_text(),
        (affine/'PackageFirst.lean').read_text(),(work/'PackageFirst.lean').read_text()))
    for name in mods:
        assert digest(work/(name+'.lean'))==result['sources'][name],name
        run('lean','-DwarningAsError=true','-o',name+'.olean',name+'.lean')
        assert digest(work/(name+'.olean'))==result['interfaces'][name],name
    template=(kept/'wp/Types.lean.in').read_text()
    (work/'Types.lean').write_text(template.replace('MODULE_NAME','ReadWindows').replace('ROOT_NAMES','`CacheFlag.insertedSections,`CacheFlag.publishesSections'))
    types=subprocess.check_output(['lean','Types.lean'],cwd=work,env=env,text=True).splitlines()
    assert types==result['types']==json.loads((kept/'wp/results.json').read_bytes())['wp.KeptWindows']['types']
    for name in ('ReadWindows','Flagged','Prior','Scope'):
        run('leanchecker','--fresh',name)
