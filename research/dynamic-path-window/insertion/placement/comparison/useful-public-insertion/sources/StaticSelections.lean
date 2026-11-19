import StaticCellEdits
namespace ElfDenotation.TypedGapInsertion.StaticSites
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SymbolObservation
open NameOnly.RuntimeCore SharedDefinitionProbe

def label (c : Cell) : Bool := c.text.val == "_DYNAMIC".toUTF8.data.toList

def owner (order : ByteOrder) (c : Cell) : Nat :=
  (scalar order 2 (fun j => c.rest ⟨2+j.val,by have := j.isLt; omega⟩)).val

def isSection (order : ByteOrder) (index : Nat) (c : Cell) : Bool :=
  c.rest ⟨0,by decide⟩ == 3 && owner order c == index

def value (order : ByteOrder) (c : Cell) : UInt64 :=
  scalar64 order (fun j => c.rest ⟨4+j.val,by have := j.isLt; omega⟩)

theorem edit_info (order : ByteOrder) (v : Option UInt64) (c : Cell) :
    (edit order v c).rest ⟨0,by decide⟩ = c.rest ⟨0,by decide⟩ := by
  cases v <;> rfl

theorem edit_owner (order : ByteOrder) (v : Option UInt64) (c : Cell) :
    owner order (edit order v c) = owner order c := by
  unfold owner
  apply congrArg (fun f => (scalar order 2 f).val)
  funext j
  cases v with
  | none => rfl
  | some v => simp only [edit,dite_eq_right (by have := j.isLt; omega : ¬(4 ≤ 2+j.val ∧ 2+j.val < 12))]

theorem edit_value (order : ByteOrder) (v : UInt64) (c : Cell) :
    value order (edit order (some v) c) = v := by
  unfold value
  apply (scalar64 order).eq_symm_apply.mp
  funext j
  simp [edit,show 4+j.val < 12 by have := j.isLt; omega]

theorem edit_section (order : ByteOrder) (v : Option UInt64) (c : Cell) (n : Nat) :
    isSection order n (edit order v c) = isSection order n c := by simp only [isSection,edit_info,edit_owner]

theorem select_edited (order : ByteOrder) (values : Nat → Option UInt64) (cells : List Cell)
    (p : Cell → Bool) (stable : ∀ i c, p (edit order (values i) c) = p c)
    (one : cells.zipIdx.filter (fun e => p e.1) = [(c,i)]) :
    (edited order values cells).zipIdx.filter (fun e => p e.1) = [(edit order (values i) c,i)] := by
  let f (e : Cell × Nat) := (edit order (values e.2) e.1,e.2)
  have ids : (edited order values cells).zipIdx = cells.zipIdx.map f := by
    apply List.ext_getElem
    · simp [edited]
    · intro k h j
      simp [edited,f,List.getElem_zipIdx]
  rw [ids,List.filter_map]
  change (cells.zipIdx.filter (fun e => p (edit order (values e.2) e.1))).map f = _
  simp only [stable, one,List.map_cons,List.map_nil,f]
end ElfDenotation.TypedGapInsertion.StaticSites
