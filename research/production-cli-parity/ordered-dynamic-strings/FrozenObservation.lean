import Patchelf.Elf.ClassPathSlot
import FrozenFold

namespace Patchelf.Elf.ClassView.StoredRunpath
open StoredNeeded

theorem set_fresh_observe (s : Source v src text r ss i)
    (seen : refStrings (r.head.pool.file.bytes src) r.rows.toArray = .ok before) :
    ∃ out, setClassPath src text false none page keepOld = .ok out ∧
      observe out = .ok (before.push (29,text),r.names) := by
  obtain ⟨out,run,fresh,_⟩ := set_fresh s (page := page) (keepOld := keepOld)
  have raw := (setClassPath_stored s.viewSource s.preparation s.allocation (page := page) (keepOld := keepOld)).1
  have same := Except.ok.inj (run.symm.trans raw)
  have pool : r.head.pool.file.bytes out = r.head.pool.file.bytes src := by
    rw [same]
    exact StoredNeeded.emit_read s.allocation.2 (by simp [makePlan,Plan.frame])
  have added := frozen_push seen (by decide : (29:Nat) == 1 || 29 == 14 || 29 == 15 || 29 == 29) s.denotes
  refine ⟨out,run,?_⟩
  simpa [observe,fresh,pool,Bind.bind,Except.bind,Pure.pure,Except.pure] using
    congrArg (fun result => result.map fun rows => (rows,r.names)) added

end Patchelf.Elf.ClassView.StoredRunpath
