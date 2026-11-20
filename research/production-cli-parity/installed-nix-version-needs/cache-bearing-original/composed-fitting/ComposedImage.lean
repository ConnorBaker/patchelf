import SourceAcquisition
import CacheOutput
open Patchelf Patchelf.Elf ClassView StoredNeeded
namespace Patchelf.Elf.ResolutionCache.Phases

def FullOutput.image (q : FullOutput src text pe dest files) :
    Except String {t // pathNameSource (emit (emit src q.b.x.val) q.a.f.plan.words)=.ok (some t) ∧ t.view=q.b.v} := do
  let ws := q.a.f.plan.words ++ q.b.x.val
  if ok : Licensed src ws [] then
    have out : emit (emit src q.b.x.val) q.a.f.plan.words = emit src ws := emit_join .. 
    have viewOut := out ▸ q.noteWords.values.1
    let ⟨t,opened,geom⟩ ← CacheRoles.acquireImage src ws ok q.b.v viewOut
    return ⟨t,out ▸ opened,geom⟩
  throw "source write words disagree"
end Patchelf.Elf.ResolutionCache.Phases
