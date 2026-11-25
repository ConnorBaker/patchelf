import Debug

open Editor Editor.Dynamic JointDebug

theorem debug_slots_for_path_tag (tag : Nat) (h : tag ≠ 21)
    (base strSize arrayVA arrayLen poolVA poolSize verVA : Nat) (rows : List WordRow) :
    slots base (rows.map fun r =>
      (FirstRunpath.assignment strSize arrayVA arrayLen poolVA poolSize verVA r.1 tag).getD r) =
    slots base rows := by
  have keep (r : WordRow) :
      (((FirstRunpath.assignment strSize arrayVA arrayLen poolVA poolSize verVA r.1 tag).getD r).1 == 21)
        = (r.1 == 21) := by
    unfold FirstRunpath.assignment
    split <;> simp_all
  simp only [slots, List.map_map, Function.comp_def, keep]

-- Substituting DEBUG itself would enroll an additional slot.
example : slots 0 ([(13,0)].map fun r =>
    (FirstRunpath.assignment 0 0 0 0 0 0 r.1 21).getD r) = [8] := rfl
