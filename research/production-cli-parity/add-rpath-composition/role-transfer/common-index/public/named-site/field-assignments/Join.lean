import Model
open Patchelf Elf CLI ClassView MappedPathSet StoredNeeded
namespace FieldAssignments

theorem oneValue (ok : Licensed src ws rs) (aRequested : (field,a) ∈ ws)
    (bRequested : (field,b) ∈ ws) : a = b :=
  (emit_word ok aRequested).symm.trans (emit_word ok bRequested)

theorem realize_eq (src : ByteArray) (ws : Words) (rs : List Span) :
    realize src ws rs = (do
      need (decide (Licensed src ws rs)) "incompatible shared path-index bytes"
      return emit src ws) := by
  by_cases h : Licensed src ws rs
  · simp [realize,need,h,(split_license ..).mpr h,split_emit h]
  · have no := mt (split_license src ws rs).mp h
    simp [realize,need,h,no,Bind.bind,Except.bind]

theorem fromPlan_eq (src text : ByteArray) (p : Plan) (goals : Array ByteArray) :
    fromPlan src text p goals = storedFromPlan src text p goals := by
  unfold fromPlan storedFromPlan
  congr 1
  funext
  cases hp : p.sites[0]? with
  | none => rfl
  | some first =>
    simp only [assignPathIndices,planPathIndices]
    cases hc : PathIndex.prepare p.sites text (fun _ => true) goals p.sites.toList with
    | error => rfl
    | ok picked =>
      cases picked with
      | none => rfl
      | some xs =>
        simp only [Bind.bind,Except.bind,Pure.pure,Except.pure,realize_eq]
        cases need (decide (Licensed src (PathIndex.words p.format xs ++ p.fixed) p.reads))
          "incompatible shared path-index bytes" <;> rfl

theorem ordinary_eq : ordinary = storedRoleAppend := by
  funext
  simp only [ordinary,storedRoleAppend,fromPlan_eq]
  rfl

end FieldAssignments
