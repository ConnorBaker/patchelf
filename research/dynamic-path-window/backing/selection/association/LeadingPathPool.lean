import DirectBoundary
import RoleFacts
import WPSuccess
namespace ElfDenotation.SharedDynamicFormat
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles NameOnly.RuntimeCore SharedDocument
open Std.WP Lean.Order
set_option experimental.vcgen true
set_option backward.isDefEq.respectTransparency false
private theorem attach_ok {x : Except ε α} (h : x = .ok a) :
    MonadAttach.attach x = .ok (⟨a,h⟩ : Subtype (MonadAttach.CanReturn x)) := by
  cases h
  rfl
private theorem source_owner (before : DirectBoundary.Boundary source) :
    ownerValues dynamicOwners poolOwner before.image.dynamic.rows =
      .ok (some (before.image.dynamic.pool.address,before.image.dynamic.pool.size)) ∧
    before.image.dynamic.pool.address+before.image.dynamic.pool.size ≤ 2^64 := by
  have spec : Triple (SharedDocument.decode source) True (fun image =>
      ownerValues dynamicOwners poolOwner image.dynamic.rows =
        .ok (some (image.dynamic.pool.address,image.dynamic.pool.size)) ∧
      image.dynamic.pool.address+image.dynamic.pool.size ≤ 2^64) (fun _ => True) := by
    vcgen [SharedDocument.decode,SharedDynamicFormat.decode,decodePool,mapExtent]
    all_goals simp_all
  exact spec.post_of_ok trivial before.imageRead

/-- Removing a leading path leaves the registered pool owner unchanged. The
actual target mapper and file bound provide the stationary physical realization. -/
theorem decodePool_path_tail (before : DirectBoundary.Boundary source)
    (leading : before.image.dynamic.rows = head::rest)
    (path : head.1.val = 15 ∨ head.1.val = 29)
    (mapping : mapped (segments programs) before.image.dynamic.pool.address before.image.dynamic.pool.size =
      .ok before.image.dynamic.pool.offset)
    (fits : before.image.dynamic.pool.offset+before.image.dynamic.pool.size ≤ target.size) :
    decodePool dynamicOwners target programs before.image.dynamic.rows.tail = .ok before.image.dynamic.pool := by
  obtain ⟨owner,nowrap⟩ := source_owner before
  have unregistered : (registry dynamicOwners).lookup head.1.val = none := by
    rcases path with h|h <;> rw [h] <;> rfl
  have ignored : rowReferences dynamicOwners head = [] := by
    rw [rowReferences_eq,unregistered]
  have owners : ownerValues dynamicOwners poolOwner rest =
      .ok (some (before.image.dynamic.pool.address,before.image.dynamic.pool.size)) := by
    have refs : references dynamicOwners before.image.dynamic.rows = references dynamicOwners rest := by
      simp only [leading,references,List.flatMap_cons,ignored,List.nil_append]
    unfold ownerValues at owner ⊢
    rw [refs] at owner
    exact owner
  rw [leading]
  simp only [List.tail_cons,decodePool,owners,Bind.bind,Except.bind]
  simp only [mapExtent,dite_eq_left nowrap,attach_ok mapping,Bind.bind,Except.bind]
  simp [fits,Pure.pure,Except.pure]
end ElfDenotation.SharedDynamicFormat
