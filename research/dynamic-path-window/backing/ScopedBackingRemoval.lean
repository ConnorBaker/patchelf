import PreparedRemoval
import GlibcPHTObserver
import AfterHeaderPage

namespace ElfDenotation.ScopedBackingRemoval
open Growth DirectBoundary JointOperationSpecification IsolatedLoad

def separate (before : Boundary src) (page budget : Nat) (keepPhdr : Bool) :
    Except String {target : Buffer // target.size ≤ budget} := do
  let image := before.image
  let [rw] := image.programs.filter (fun p => p.kind.val == 1 && p.flags.val == 6)
    | throw "expected one writable LOAD"
  require (image.header.kind.val == 3 && image.header.machine.val == 183 &&
    image.header.phentsize.val == 56 && image.header.shentsize.val == 64 &&
    !(image.programs.any fun p => p.kind.val == 6) && rw.alignment.val > 0 &&
    page > 0 && rw.alignment.val % page == 0 &&
    rw.offset.val % rw.alignment.val == rw.address.val % rw.alignment.val) "source alignment or row width"
  let sink := if keepPhdr then CongruentPlacement.afterHeaderPage src.size rw.address.val
      rw.alignment.val image.header.phoff.val page
    else CongruentPlacement.nextCongruent src.size rw.address.val rw.alignment.val
  require (sink+rw.fileSize.val ≤ budget) "insufficient output budget"
  PreparedRemoval.prepare src before rw sink budget

/-- The page and address observation are chosen by the caller before construction. -/
def realize (src : Buffer) (page budget : Nat) (keepPhdr : Bool) :
    Except String {target : Buffer // target.size ≤ budget ∧
      ∃ (before : Boundary src) (after : Boundary target),
        readBoundary src = .ok before ∧ readBoundary target = .ok after ∧
        RemoveMeaning before after ∧ (keepPhdr = true →
          ∃ addr, GlibcPHTObserver.image page 0 before.image = .ok addr ∧
            GlibcPHTObserver.image page 0 after.image = .ok addr)} := do
  let before ← MonadAttach.attach (readBoundary src)
  let image := before.val.image
  let construction ← separate before.val page budget keepPhdr
  let target := construction.val
  let after ← MonadAttach.attach (readBoundary target)
  if h : (removeChecks before.val after.val).all Prod.snd = true then
    have effect : RemoveMeaning before.val after.val := by
      simpa [RemoveMeaning,removeChecks,List.all_cons] using h
    if hk : keepPhdr = true then
      let addr ← MonadAttach.attach (GlibcPHTObserver.image page 0 image)
      if hp : GlibcPHTObserver.image page 0 after.val.image = .ok addr.val then
        return ⟨target,construction.property,before.val,after.val,before.property,
          after.property,effect,fun _ => ⟨addr.val,addr.property,hp⟩⟩
      else throw "selected PHT link address changed"
    else
      return ⟨target,construction.property,before.val,after.val,before.property,
        after.property,effect,fun h => (hk h).elim⟩
  else throw "path removal or retained version requirements differ"

end ElfDenotation.ScopedBackingRemoval
