"""Materialize the exact two public before/after programs for every source and request."""
from pathlib import Path
import subprocess as sp
import sys

repo,stage=map(Path,sys.argv[1:])
base='1707d35e2'
def old(path):
    return sp.check_output(['git','-C',repo,'show',base+':editor/'+path],text=True)
search=old('Editor/SearchPath.lean')
body=search[search.index('def shrink '):search.index('@[extern',search.index('def shrink '))]
body=body[:body.index('\n\n')].replace('def shrink ','def priorShrink ',1)
n=old('proofs/NixFixup.lean');n=n[n.index('def fromOriginal '):n.index('\nend NixFixup')]
installed=(stage/'editor/proofs/NixFixup.lean').read_text()
assert n in installed
out='''import NixPackage
import Compat
open Editor
namespace Editor.SearchPath
'''+body+'''
theorem prior_shrink [Monad m] (ask : ByteArray → m Bool) (s : ByteArray) (needed limits : List ByteArray)
    (trace : Option (ByteArray → m Unit)) : priorShrink ask s needed limits trace = shrink ask s needed limits trace := rfl
end Editor.SearchPath
namespace NixFixup
'''+n.replace('def fromOriginal ','def oldFromOriginal ',1).replace('SearchPath.shrink (m := Id)','SearchPath.priorShrink (m := Id)')+'''
theorem prior_result (src : ByteArray) (eligible : ByteArray → Bool) :
    oldFromOriginal src eligible = fromOriginal src eligible := rfl
end NixFixup
'''
(stage/'PriorNix.lean').write_text(out)
q=old('proofs/PathConstruction.lean');q=q[:q.index('namespace FitPath')].replace('import ForceStage','import PathConstruction')+'''namespace FitPath
open private editedRef names sizeAfter finish from PathConstruction
'''+q[q.index('def certify '):].replace('def certify ','def priorCertify ',1).replace(':= put ▸ g.updated',':= by rw [put]; exact g.updated').replace('end FitPath','''theorem prior_wheel (src : ByteArray) (req : Request) (tag : Nat) :
    priorCertify src req tag = certify src req tag := by
  simp only [priorCertify,certify,finish,ForcedGeometry.Changed.reframe,bind_assoc,pure_bind]
  rfl
end FitPath''')
(stage/'PriorWheel.lean').write_text(q)
