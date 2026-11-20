import NameAdmission
import NameSectionAdmission
import GuardedNameChoice
import GeneralCounts
import FinalUseful

namespace Patchelf.Elf.ClassView.RuntimePathStop
open StoredNeeded Patchelf.CLI Patchelf.Research.Soname NameWalk
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq

def RetainedRemoval (src : ByteArray) (r : Read) := ∃ dst roles,
    pathNameSource src = .ok (some roles) ∧ remove src = .ok dst ∧
    read dst = .ok {r with rows := r.rows.filter DynamicRows.retained} ∧ remove dst = .ok dst ∧
    pathNameRoles dst = .ok (some roles.meaning.withoutPaths) ∧
    checkRemoval src dst (some roles) = .ok () ∧
    (do chooseRemoval src (← pathNameSource src) (removeRuntimePaths src)) = .ok dst

private theorem preferred_at (h : read src = .ok r)
    (p : r.rows.all DynamicRows.retained ≠ true)
    (lic : Licensed src (r.words src) (r.frame src)) : remove src = .ok (emit src (r.words src)) := by
  unfold remove
  rw [h]
  change (if r.rows.all DynamicRows.retained then _ else _) = _
  rw [if_neg p]
  change (if Licensed src (r.words src) (r.frame src) then _ else _) = _
  rw [if_pos lic]; rfl

private theorem changedResult (seen : read src = .ok r) (present : r.rows.all DynamicRows.retained ≠ true)
    (licensed : Licensed src (r.words src) (r.frame src)) (roots : FixedPair r.head.v src (emit src (r.words src)))
    (sections : SectionsKeep r.head.v r.head.v.format src (emit src (r.words src)))
    (pairs : TextKeep r.head.v.format r.head.v src (emit src (r.words src)) roots.worlds PathStrings.withoutPaths id) :
    RetainedRemoval src r := by
  obtain ⟨m,firstM,lastM⟩ := removed_of_steps roots.source roots.output sections pairs
  obtain ⟨roles,old,e⟩ := original_role firstM
  rw [← e] at lastM
  obtain ⟨dst,ran,fresh,again⟩ := useful_remove_again seen (Or.inr licensed)
  have exactOut := preferred_at seen present licensed
  have outEq := Except.ok.inj (ran.symm.trans exactOut)
  have reopened : pathNameRoles dst = .ok (some roles.meaning.withoutPaths) := outEq ▸ lastM
  exact ⟨dst,roles,old,ran,fresh,again,reopened,elected_guard old reopened,checked_first old ran reopened⟩

/-- Every decision reads the original file or a prediction at a particular
    elected span. Emitted observations occur only in the erased conclusions. -/
def fixedRoleInputs (src : ByteArray) : Except String (PLift (∃ r, read src = .ok r ∧ RetainedRemoval src r)) := do
  let ⟨r,seen⟩ ← marked (read src)
  if absent : r.rows.all DynamicRows.retained then
    let ⟨old,acquired⟩ ← marked (pathNameSource src)
    match hn : old with
    | none => throw "inactive name reader"
    | some roles =>
      let ⟨same⟩ ← demand ((roles.meaning == roles.meaning.withoutPaths) = true) "mapped or linked path remains"
      return ⟨by
        have original : pathNameSource src = .ok (some roles) := hn ▸ acquired
        have noChange : remove src = .ok src := by
          simp [remove,seen,absent,Bind.bind,Except.bind,pure,Except.pure]
        obtain ⟨dst,ran,fresh,again⟩ := useful_remove_again seen (Or.inl absent)
        have sameDst := Except.ok.inj (ran.symm.trans noChange)
        subst dst
        have out : pathNameRoles src = .ok (some roles.meaning.withoutPaths) := by
          rw [pathNameRoles,original]
          exact congrArg (fun m => Except.ok (some m)) (eq_of_beq same)
        exact ⟨r,seen,src,roles,original,ran,fresh,again,out,elected_guard original out,
          checked_first original ran out⟩⟩
  else
    let ws := r.words src
    let ⟨lic⟩ ← demand (Licensed src ws (r.frame src)) "removal conflicts with source"
    let fixed ← fixedPair seen lic
    let ⟨sectionFacts⟩ ← qualifySectionsText r.head.v src ws
    let ⟨worlds⟩ ← collect (fun (w : World) => collect (fun o =>
      rolePairText r.head.v src ws (generalCounts r.head.v src ws) w.2.1 o) w.2.2) fixed.worlds
    return ⟨r,seen,changedResult seen absent lic fixed sectionFacts.toSectionsKeep ⟨sectionFacts.text,worlds⟩⟩

theorem fixed_role_removal (passed : (fixedRoleInputs src).isOk = true) :
    ∃ r, read src = .ok r ∧ RetainedRemoval src r := by
  cases h : fixedRoleInputs src with
  | error why => simp [h,Except.isOk,Except.toBool] at passed
  | ok cert => exact cert.down
end Patchelf.Elf.ClassView.RuntimePathStop
#print axioms Patchelf.Elf.ClassView.RuntimePathStop.fixed_role_removal
