import ActionComparison
import Equivalence
import OldPublic
namespace Patchelf.Research.StoredSoname
open Patchelf Elf ClassView StoredNeeded CLI Research
private theorem bindCongr (x : Except String α) {f g : α → Except String β} (h : ∀ z, f z = g z) :
    (x >>= f) = (x >>= g) := congrArg (x >>= ·) (funext h)

/-- All source files, operands and bounds have the same qualified-command admission and diagnostics. -/
theorem commandDomain (extent : Nat) (src text : ByteArray) :
    (do let _ ← Old.prepareCommand extent src text; pure ()) =
    (do let _ ← prepareCommand extent src text; pure ()) := by
  simp only [Old.prepareCommand,prepareCommand,Old.prepareVersioned,prepareVersioned,Old.prepare,prepare,
    bind_assoc,pure_bind]
  apply bindCongr; intro z; obtain ⟨v,hv⟩ := z
  apply bindCongr; intro z; cases z
  apply bindCongr; intro z; cases z
  apply bindCongr; intro p
  have h := ActionComparison.roles_before (ws := p.words) (text := text) hv
  cases old : BaselineAction.qualifyRoles v src p.words text hv <;> cases new : Soname.qualifyProjection v src p.words (sonameRequest · text) id hv
  all_goals simp only [old,new,bind,Except.bind,pure,Except.pure] at h ⊢
  all_goals try contradiction
  all_goals try (cases h; rfl)
  have eq := Except.ok.inj h
  rename_i left right
  let identity := fun (rows : List Soname.Refs) => rows.all (fun row => sonameMeaning row == some text) = false
  by_cases ed : identity right.before
  · have ed' : identity left.before := eq ▸ ed
    dsimp [identity] at ed ed'
    simp only [rel_eq new,linked_eq new,runtime_eq new,Soname.demand,dif_pos ed,dif_pos ed']
  · have ed' : ¬identity left.before := eq ▸ ed
    dsimp [identity] at ed ed'
    simp only [Soname.demand,dif_neg ed,dif_neg ed']
theorem versionedDomain (extent : Nat) (src text : ByteArray) :
    (do let _ ← Old.prepareVersioned extent src text; pure ()) =
    (do let _ ← prepareVersioned extent src text; pure ()) := by
  simp only [Old.prepareVersioned,prepareVersioned,Old.prepare,prepare,
    bind_assoc,pure_bind]
  apply bindCongr; intro z; obtain ⟨v,hv⟩ := z
  apply bindCongr; intro z; cases z
  apply bindCongr; intro z; cases z
  apply bindCongr; intro p
  have h := ActionComparison.roles_before (ws := p.words) (text := text) hv
  cases old : BaselineAction.qualifyRoles v src p.words text hv <;> cases new : Soname.qualifyProjection v src p.words (sonameRequest · text) id hv
  all_goals simp only [old,new,bind,Except.bind,pure,Except.pure] at h ⊢
  all_goals try contradiction
  all_goals try (cases h; rfl)
  have eq := Except.ok.inj h
  rename_i left right
  let identity := fun (rows : List Soname.Refs) => rows.all (fun row => sonameMeaning row == some text) = false
  by_cases ed : identity right.before
  · have ed' : identity left.before := eq ▸ ed
    dsimp [identity] at ed ed'
    simp only [rel_eq new,linked_eq new,runtime_eq new,Soname.demand,dif_pos ed,dif_pos ed']
  · have ed' : ¬identity left.before := eq ▸ ed
    dsimp [identity] at ed ed'
    simp only [Soname.demand,dif_neg ed,dif_neg ed']
theorem preparedDomain (src text : ByteArray) :
    (do let _ ← Old.prepare src text; pure ()) =
    (do let _ ← prepare src text; pure ()) := by
  simp only [Old.prepare,prepare,
    bind_assoc,pure_bind]
  apply bindCongr; intro z; obtain ⟨v,hv⟩ := z
  apply bindCongr; intro z; cases z
  apply bindCongr; intro z; cases z
  apply bindCongr; intro p
  have h := ActionComparison.roles_before (ws := p.words) (text := text) hv
  cases old : BaselineAction.qualifyRoles v src p.words text hv <;> cases new : Soname.qualifyProjection v src p.words (sonameRequest · text) id hv
  all_goals simp only [old,new,bind,Except.bind,pure,Except.pure] at h ⊢
  all_goals try contradiction
  all_goals try (cases h; rfl)
  have eq := Except.ok.inj h
  rename_i left right
  let identity := fun (rows : List Soname.Refs) => rows.all (fun row => sonameMeaning row == some text) = false
  by_cases ed : identity right.before
  · have ed' : identity left.before := eq ▸ ed
    dsimp [identity] at ed ed'
    simp only [rel_eq new,Soname.demand,dif_pos ed,dif_pos ed']
  · have ed' : ¬identity left.before := eq ▸ ed
    dsimp [identity] at ed ed'
    simp only [Soname.demand,dif_neg ed,dif_neg ed']
end Patchelf.Research.StoredSoname
#print axioms Patchelf.Research.StoredSoname.commandDomain
#print axioms Patchelf.Research.StoredSoname.versionedDomain
#print axioms Patchelf.Research.StoredSoname.preparedDomain
