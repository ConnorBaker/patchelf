import Objects
open Patchelf Elf ClassView StoredNeeded MappedPathSet VersionSupport
namespace StoredPreflight

private def require' (p : Prop) [Decidable p] (msg : String) : Except String (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error msg

private def coord (r : PathNameRole) := dynamicValue r.rows 6 "ambiguous object symbols" "missing object symbols"
private def size (s : PathNameSource) (r : PathNameRole) :=
  (r.symbols.foldl (fun n names => max n names.size) 0)*s.view.format.symbol.size

private def backed (src : ByteArray) (ws : Words) (s : PathNameSource) (r : PathNameRole) : Bool :=
  match coord r with
  | .error _ => true
  | .ok addr => match s.view.runtimeOrigin (some r.layers) src addr (size s r) with
    | .ok span => decide (Licensed src ws [span])
    | .error _ => false

private theorem resourceOf (ok : backed src ws s r = true) (found : coord r = .ok addr) :
    VirtualFrame src ws s.view r.layers addr (size s r) := by
  simp only [backed,found] at ok
  split at ok
  · rename_i span eq; exact ⟨span,eq,of_decide_eq_true ok⟩
  · contradiction

private def headers (v : View) (i : Nat) := (v.format.sectionTable.locate · (v.shBase i))
private def symbols (v : View) (tab : ClassView.Section) (j : Nat) := (v.format.symbol.locate · (tab.file.pos+j*v.format.symbol.size))
private def rowOK (src : ByteArray) (ws : Words) (loc : Slot → Span) := decide (Licensed src ws (DormantFrame.slots.map loc))
private def hasValues (src : ByteArray) (s : PathNameSource) (r : PathNameRole) : Bool :=
  match runtimeObjects src s r with | .ok [] => false | _ => true

private theorem noValues (h : hasValues src s r = false) : runtimeObjects src s r = .ok [] := by
  unfold hasValues at h
  split at h <;> simp_all

/-- This reads the original section/symbol rows and elected source loads. It never opens a proposed file. -/
def acquire (src : ByteArray) (ws : Words) (s : PathNameSource) :
    Except String (PLift (OriginalObjects src ws s ∧ EmptySections s.view ∧ EmptyRoles s)) := do
  let v := s.view
  let ⟨hh⟩ ← require' ((List.range v.sections.size).all (fun i => rowOK src ws (headers v i)) = true) "object section-header read changed"
  let ⟨syms⟩ ← require' (v.sections.zipIdx.toList.all (fun (tab,_) =>
    !(tab.kind == 2 || tab.kind == 11) || (List.range (tab.file.len/v.format.symbol.size)).all
        (fun j => rowOK src ws (symbols v tab j))) = true) "declared symbol row changed"
  let ⟨ov,oe⟩ ← marked (pathObjects src s)
  let [] := ov | throw "nonempty declared object data"
  let ⟨rows⟩ ← require' (s.worlds.all (fun w => w.2.all (fun r => !hasValues src s r && backed src ws s r)) = true)
    "runtime object value or unprotected symbol table"
  let ⟨secs⟩ ← require' (v.sections.zipIdx.toList.all (fun a => a.1.kind != 0x6ffffffe) = true) "linked VERNEED section"
  let ⟨abs⟩ ← require' (s.worlds.all (fun w => w.2.all (fun r =>
      (r.rows.filter (·.1 == 0x6ffffffe)).isEmpty && r.uses.isEmpty)) = true) "mapped version demands or relocation uses"
  return ⟨by
    refine ⟨⟨?_,?_,oe,?_⟩,?_,?_⟩
    · intro i hi
      exact of_decide_eq_true (List.all_eq_true.mp hh i (List.mem_range.mpr (by simpa using hi)))
    · intro tab i member kind j hj
      have h := List.all_eq_true.mp syms (tab,i) (Array.mem_toList_iff.mpr member)
      rcases kind with k|k <;> simp [k] at h <;> exact of_decide_eq_true (h j hj)
    · intro w hw r hr
      have h := Bool.and_eq_true_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp rows w hw) r hr)
      exact ⟨noValues (by simpa using h.1),fun _ got => resourceOf h.2 got⟩
    · intro a ha
      simpa using List.all_eq_true.mp secs a ha
    · intro w hw r hr
      exact Bool.and_eq_true_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp abs w hw) r hr)⟩
end StoredPreflight
