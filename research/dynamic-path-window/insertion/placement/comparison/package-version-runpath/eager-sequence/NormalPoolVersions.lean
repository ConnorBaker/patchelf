import NormalPoolFrames
import PackageVersionRunpath
import PackageVersionContraction
namespace ElfDenotation.PackageVersions
open Growth LocalRoles RoleCore RuntimeSymbolBindings RelocationNames SymbolRunpathChoice
local instance : QueryPolicy := aarch64Names

theorem pool_versions (hit : NormalRunpath.pool src text PackageVersionRunpath.permits = .ok result) :
    ∃ value, observe src = .ok value ∧ observe result.middle = .ok value ∧ observe result.output = .ok value := by
  obtain ⟨r,d,ins,del,hm,ho⟩ := NormalRunpath.pool_trace hit
  obtain ⟨p,i,w,checked,_,fr,rm,fr',rt,mem⟩ := setWith_removal_frames ins del
  obtain ⟨_,vers⟩ := Bool.and_eq_true_iff.mp checked
  cases old : captureAt src p.input with
  | error e => simp [old] at vers
  | ok data =>
    simp only [old] at vers
    have mid := capture_frame old vers fr i
    have cover : Covered [(slot p.input,8)] w := by
      intro a member
      obtain rfl := List.mem_singleton.mp member
      exact ⟨(slot p.input,16),mem,Nat.le_refl _,by simp⟩
    have final := capture_after_removal mid (safe_mono cover vers) fr'
    have filtered : captureAt d.target (CommonRemoval.updated (append p.input i))=.ok data := by
      unfold CommonRemoval.updated
      rw [capture_retained, capture_append_input]
      exact final
    let value := (pairMeaning PackageNeed.meaning data.1,pairMeaning PackageDefinition.meaning data.2)
    refine ⟨value,?_,?_,?_⟩
    · simp [observe,p.inputRead,old,Bind.bind,Except.bind,Pure.pure,Except.pure,value]
    · simp [observe,hm,rm,mid,Bind.bind,Except.bind,Pure.pure,Except.pure,value]
    · simp [observe,ho,rt,filtered,Bind.bind,Except.bind,Pure.pure,Except.pure,value]

end ElfDenotation.PackageVersions
