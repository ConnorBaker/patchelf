import Patchelf.Elf.NeededReplacement
namespace Patchelf.Elf.NeededReplacement
open StoredNeeded ClassView

theorem stored_schedule (absent : (noRuntimeCache src.size).run src = .ok ((),frame))
    (resources : (requirements src.size).run src = .ok (((f,sites),aux),reads))
    (solution : assign src pairs f sites = .ok a)
    (licensed : Licensed src (writes sites a.val) (frame ++ reads)) :
    foreignStored src pairs = .ok (emit src (writes sites a.val)) := by
  have pm {α} {q : Except String α} {x : α} (h : q = .ok x) :
      marked q = .ok ⟨x,h⟩ := by cases h; rfl
  unfold foreignStored
  simp only [absent,Bind.bind,Except.bind,setFramed]
  rw [pm resources]
  simp only [solution,licensed,dif_pos,pure,Except.pure]

def storedPlan (src : ByteArray) (pairs : List Names) :
    Except String {ws : Words // foreignStored src pairs = .ok (emit src ws)} := do
  let ⟨((),frame),hp⟩ ← marked ((noRuntimeCache src.size).run src)
  let ⟨(((f,sites),_aux),reads),hs⟩ ← marked ((requirements src.size).run src)
  let ⟨a,ha⟩ ← marked (assign src pairs f sites)
  let ws := writes sites a.val
  if lic : Licensed src ws (frame ++ reads) then return ⟨ws,stored_schedule hp hs ha lic⟩
  throw "physical stored plan unavailable"

end Patchelf.Elf.NeededReplacement
