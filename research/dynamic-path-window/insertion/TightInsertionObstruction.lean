import DynamicPrefixTransport
import RoleFacts
import WPSuccess
set_option experimental.vcgen true
namespace ElfDenotation.TightInsertionObstruction
open Growth Growth.FormatSpec ScalarDescriptionProbe NameOnly.RuntimeCore
open Std.WP Lean.Order

theorem readDynamic_capacity (success : readDynamic source order programs = .ok rows) :
    ∃ selected, programs.filter (fun row => row.kind.val == 2) = [selected] ∧
      rows.length < selected.fileSize.val / 16 := by
  have spec : Triple (readDynamic source order programs) True
      (fun rows => ∃ selected, programs.filter (fun row => row.kind.val == 2) = [selected] ∧
        rows.length < selected.fileSize.val / 16) (fun _ => True) := by
    vcgen [readDynamic]
    rename_i loadResult loadEq selectedEq fileResult fileEq mappedEq offsetResult offsetEq result walked
    refine ⟨selected,selectedEq,?_⟩
    have capacity := (UsefulConstruction.dynamicPrefix_terminal walked).1
    simpa only [(LocalRoles.RoleCore.mapExtent_fields mappedEq).2,show rowSize (dynamic .elf64) = 16 from rfl] using capacity
  exact Except.of_eq_wp success (fun result => match result with
    | .ok rows => ∃ selected, programs.filter (fun row => row.kind.val == 2) = [selected] ∧
        rows.length < selected.fileSize.val / 16
    | .error _ => True) (spec.le_wp trivial)

/-- Agreement with the first three actual source rows fixes the unique runtime
DYNAMIC owner, even if the target chooses a different total program count. -/
theorem readDynamic_prefix_capacity (first second owner : Program)
    (firstKind : first.kind.val ≠ 2) (secondKind : second.kind.val ≠ 2)
    (ownerKind : owner.kind.val = 2)
    (leadingRows : programs.take 3 = [first,second,owner].take programs.length)
    (success : readDynamic source order programs = .ok rows) :
    rows.length < owner.fileSize.val / 16 := by
  obtain ⟨selected,chosen,capacity⟩ := readDynamic_capacity success
  have ownerMember : owner ∈ programs := by
    cases programs with
    | nil => simp at chosen
    | cons x xs =>
      cases xs with
      | nil =>
        have same : x = first := by simpa using leadingRows
        subst x
        simp [firstKind] at chosen
      | cons y ys =>
        cases ys with
        | nil =>
          have same : x = first ∧ y = second := by simpa using leadingRows
          obtain ⟨rfl,rfl⟩ := same
          simp [firstKind,secondKind] at chosen
        | cons z zs =>
          have enough : [first,second,owner].length ≤ (x::y::z::zs).length := by simp
          rw [List.take_of_length_le enough] at leadingRows
          have same : x = first ∧ y = second ∧ z = owner := by simpa using leadingRows
          simp [same.2.2]
  have member : owner ∈ programs.filter (fun row => row.kind.val == 2) :=
    List.mem_filter.mpr ⟨ownerMember,by simp [ownerKind]⟩
  rw [chosen] at member
  have equal : owner = selected := by simpa using member
  simpa only [← equal] using capacity

/-- Tight n-live-row capacity cannot decode an additional live row and NULL. -/
theorem no_spare_insertion (first second owner : Program)
    (firstKind : first.kind.val ≠ 2) (secondKind : second.kind.val ≠ 2)
    (ownerKind : owner.kind.val = 2)
    (leadingRows : programs.take 3 = [first,second,owner].take programs.length)
    (tight : owner.fileSize.val = (oldLive+1)*16)
    (inserted : oldLive+1 ≤ rows.length)
    (success : readDynamic source order programs = .ok rows) : False := by
  have capacity := readDynamic_prefix_capacity first second owner firstKind secondKind ownerKind leadingRows success
  rw [tight,Nat.mul_div_cancel _ (by decide)] at capacity
  omega
end ElfDenotation.TightInsertionObstruction
