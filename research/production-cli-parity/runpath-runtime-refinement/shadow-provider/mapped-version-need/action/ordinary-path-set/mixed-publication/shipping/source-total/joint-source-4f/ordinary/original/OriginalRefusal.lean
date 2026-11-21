import FittedRefusal
open Patchelf.Elf ClassView StoredNeeded
namespace Mixed
set_option linter.unusedSimpArgs false

def originalRefused (src text : ByteArray) : Except String (PLift
    (∀ page keep, ∃ err, setClassPath src text false none page keep = .error err)) := do
  let ⟨v,hv⟩ ← marked (view src)
  let ⟨refs,refsRead⟩ ← marked (v.dynamicStrings src)
  match fasting : StoredRunpath.read src with
  | .ok _ => throw "outside separate class path reader"
  | .error why =>
    let ⟨fitted,hfit⟩ ← marked (fittedSource src text false 4096 none)
    let some a := fitted | throw "earlier same-path identity"
    let ⟨body⟩ ← MixedStorage.refusedBody src text a
    if same : linuxMips32 src = false ∧
        refs.any (fun (t,_) => t == 15 || t == 29) = true ∧ appendedPath refs 29 text = false then
      have replaced (page) (m : Bool) : ∃ why, replaceSlot src text false page none m = .error why := by
        obtain ⟨err,bad⟩ := body page
        have h : fittedSource src text false page none = .ok (some a) := hfit
        rw [MixedStage.replaceSlot_stage,h]
        exact ⟨err,bad⟩
      have badPrep : StoredRunpath.prepare v src text = .error why := by
        unfold StoredRunpath.prepare
        rw [fasting]; rfl
      have badSet : StoredRunpath.set v src text = .error why := by
        unfold StoredRunpath.set
        rw [badPrep]; rfl
      have noCap : ∃ reason, StoredRunpath.capacitySource src = .error reason := by
        unfold StoredRunpath.capacitySource
        cases h : StoredRunpath.capacityPlan src with
        | error err => exact ⟨err,rfl⟩
        | ok cap => have contradiction := cap.source; rw [fasting] at contradiction; cases contradiction
      have capacity : ∃ reason, StoredRunpath.setWithCapacity v src text = .error reason := by
        obtain ⟨reason,bad⟩ := noCap
        exact ⟨reason,by simp [StoredRunpath.setWithCapacity,badSet,bad,bind,Except.bind]⟩
      have prior : StoredRunpath.samePath src text = false := by
        simp [StoredRunpath.samePath,StoredRunpath.observe,fasting,bind,Except.bind,Except.toOption]
      return ⟨fun page keep => by
        obtain ⟨reason,capacity⟩ := capacity
        obtain ⟨err,bad⟩ := replaced page (!keep)
        refine ⟨err,?_⟩
        simp [setClassPath,hv,refsRead,same.1,same.2.1,same.2.2,bad,capacity,prior,bind,Except.bind,pure,Except.pure]⟩
    throw "outside default non-append profile"

end Mixed
#print axioms Mixed.originalRefused
