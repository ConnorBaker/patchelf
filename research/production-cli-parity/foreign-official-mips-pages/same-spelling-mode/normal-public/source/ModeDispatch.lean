import NarrowStored
import Patchelf.Elf.ClassPathSlot
open Patchelf Elf ClassView StoredNeeded
namespace ModeCommand
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
/-- Source-only dispatch facts; they do not inspect emitted bytes. -/
structure Source (src text : ByteArray) where
  v : View
  seen : view src=.ok v
  narrow : v.format.wide=false
  mips : linuxMips32 src=true
  refs : Array (Nat × ByteArray)
  strings : v.dynamicStrings src=.ok refs
  path : refs.any (fun (k,_) => k==15 || k==29)=true
  same : refs.any (fun (k,n) => pathTag k && n==text)=true

private theorem absent (s : Source src text) :
    ∃ why, StoredRunpath.setWithCapacity s.v src text=.error why ∧
      StoredRunpath.samePath src text=false := by
  obtain ⟨why,miss⟩ := StoredRunpath.read_narrow s.seen s.narrow
  refine ⟨why,?_,?_⟩
  · have prep : StoredRunpath.prepare s.v src text=.error why := by
      unfold StoredRunpath.prepare
      rw [miss]; rfl
    have cap : StoredRunpath.capacityPlan src=.error why := by
      unfold StoredRunpath.capacityPlan
      split <;> rename_i h
      · cases miss.symm.trans h; rfl
      · cases miss.symm.trans h
    have cs : StoredRunpath.capacitySource src=.error why := by
      unfold StoredRunpath.capacitySource
      rw [cap]; rfl
    unfold StoredRunpath.setWithCapacity StoredRunpath.set
    simp only [prep,cs,bind,Except.bind]
  · unfold StoredRunpath.samePath StoredRunpath.observe
    rw [miss]; rfl

/-- Algebraic continuation only: the caller's source certifiers must derive
these guards. This lemma is not an executable applicability predicate. -/
theorem set_of_mode (s : Source src text) (force : Bool)
    (mode : mipsPathMode s.v src text (if force then 15 else 29)=.ok out) :
    setClassPath src text force none page false=.ok out := by
  obtain ⟨why,miss,same⟩ := absent s
  unfold setClassPath
  simp only [s.seen,bind,Except.bind]
  cases force <;>
    simp only [Bool.false_eq_true,if_true,if_false] at mode <;>
    simp [s.strings,s.path,s.mips,s.same,mode,miss,same,pure,Except.pure]

#print axioms set_of_mode
end ModeCommand
