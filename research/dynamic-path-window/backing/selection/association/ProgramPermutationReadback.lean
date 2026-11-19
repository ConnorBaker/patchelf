import SharedDynamicFormat
import SharedLoadGeometry
import RoleFacts
import WPSuccess
set_option experimental.vcgen true
namespace ElfDenotation
open Growth Growth.FormatSpec ScalarDescriptionProbe NameOnly.RuntimeCore
open Std.WP Lean.Order

/-- The actual unique-candidate mapper is insensitive to program order. -/
theorem mapped_list_perm (left right : List Segment) (permutation : left.Perm right)
    (address width : Nat) : mapped left.toArray address width = mapped right.toArray address width := by
  let predicate := fun s : Segment => s.kind == 1 &&
    s.virtualAddress ≤ address && address+width ≤ s.virtualAddress+s.fileSize
  have filtered := permutation.filter predicate
  by_cases one : (left.filter predicate).length = 1
  · obtain ⟨selected,selectedEq⟩ := List.length_eq_one_iff.mp one
    have otherEq : right.filter predicate = [selected] :=
      List.perm_singleton.mp (selectedEq ▸ filtered.symm)
    dsimp only [predicate] at selectedEq otherEq
    simp [mapped,selectedEq,otherEq,require]
  · have other : (right.filter predicate).length ≠ 1 := by rw [← filtered.length_eq]; exact one
    dsimp only [predicate] at one other
    simp [mapped,one,other,require]
    rfl

theorem mapped_programs_perm (permutation : left.Perm right) (address width : Nat) :
    mapped (segments left) address width = mapped (segments right) address width :=
  mapped_list_perm _ _ (permutation.map _) address width
/-- Reuse the actual mapper completeness law; only the mapping proof changes. -/
theorem mapExtent_perm (source : Buffer) {left right : List Program} (permutation : left.Perm right)
    {address width : Nat} {actual : Extent source left}
    (success : mapExtent source left address width = .ok actual) :
    ∃ other, mapExtent source right address width = .ok other ∧
      other.address = actual.address ∧ other.offset = actual.offset ∧ other.size = actual.size := by
  have fields := LocalRoles.RoleCore.mapExtent_fields success
  let other : Extent source right := {actual with mapping :=
    (mapped_programs_perm permutation actual.address actual.size).symm.trans actual.mapping}
  refine ⟨other,?_,rfl,rfl,rfl⟩
  simpa only [other,fields.1,fields.2] using SharedLoadGeometry.mapExtent_complete other
theorem decodePool_perm (config : List SharedDynamicFormat.DynamicOwner) (source : Buffer)
    {left right : List Program} (permutation : left.Perm right)
    (success : SharedDynamicFormat.decodePool config source left rows = .ok pool) :
    SharedDynamicFormat.decodePool config source right rows = .ok pool := by
  have spec : Triple (SharedDynamicFormat.decodePool config source left rows) True
      (fun pool => SharedDynamicFormat.decodePool config source right rows = .ok pool) (fun _ => True) := by
    vcgen [SharedDynamicFormat.decodePool]
    rename_i ownersEq address width selectedEq mappedEq
    obtain ⟨other,otherEq,_,offset,_⟩ := mapExtent_perm source permutation mappedEq
    simp only [SharedDynamicFormat.decodePool,ownersEq,selectedEq,otherEq,
      Bind.bind,Except.bind,Pure.pure,Except.pure,offset]
  exact Except.of_eq_wp success (fun result => match result with
    | .ok pool => SharedDynamicFormat.decodePool config source right rows = .ok pool
    | .error _ => True) (spec.le_wp trivial)

theorem readDynamic_perm (source : Buffer) (order : ByteOrder)
    {left right : List Program} (permutation : left.Perm right)
    (success : readDynamic source order left = .ok rows) :
    readDynamic source order right = .ok rows := by
  have spec : Triple (readDynamic source order left) True
      (fun rows => readDynamic source order right = .ok rows) (fun _ => True) := by
    vcgen [readDynamic]
    rename_i loadResult loadEq selectedEq fileResult fileEq mappedEq offsetResult offsetEq result prefixEq
    have selectedRight : right.filter (fun row => row.kind.val == 2) = [selected] :=
      List.perm_singleton.mp (selectedEq ▸ (permutation.filter _).symm)
    obtain ⟨other,otherEq,_,offset,width⟩ := mapExtent_perm source permutation mappedEq
    have loads := permutation.all_eq (f := fun row => row.kind.val != 1 ||
      (row.fileSize.val ≤ row.memorySize.val && row.offset.val + row.fileSize.val ≤ source.size &&
       row.address.val + row.memorySize.val ≤ 2^64))
    simp only [readDynamic,← loads,loadEq,selectedRight,Bind.bind,Except.bind,
      Pure.pure,Except.pure,fileEq,otherEq,offset,width,offsetEq,prefixEq]
  exact Except.of_eq_wp success (fun result => match result with
    | .ok rows => readDynamic source order right = .ok rows
    | .error _ => True) (spec.le_wp trivial)
end ElfDenotation

