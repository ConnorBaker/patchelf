import Std.Data.HashMap.Lemmas
import Editor.Dynamic
import Batteries.Tactic.OpenPrivate

namespace FixedSpelling
open Editor Header Dynamic
open private Image image Image.strtab Image.metadata geometryQuery Image.operandQuery Image.references Image.placementReads
  Reference.name Reference.toOperand Operand.index Operand.role from Editor.Dynamic

abbrev Cells := List (Nat × UInt8)
def demands (cells : Cells) : Std.HashMap Nat UInt8 := Std.HashMap.ofList cells

/-- At each original address take its required byte, or retain the input byte if unconstrained. -/
def install (src : ByteArray) (cells : Cells) : ByteArray :=
  let table := demands cells
  ⟨src.data.mapIdx fun i byte => table[i]?.getD byte⟩

def Compatible (src : ByteArray) (cells : Cells) : Prop :=
  let table := demands cells
  ∀ p ∈ cells, p.1 < src.size ∧ table[p.1]? = some p.2

instance (src : ByteArray) (cells : Cells) : Decidable (Compatible src cells) :=
  inferInstanceAs (Decidable (∀ p ∈ cells, p.1 < src.size ∧ (demands cells)[p.1]? = some p.2))

theorem install_spec (src : ByteArray) (cells : Cells) (h : Compatible src cells) :
    (install src cells).size = src.size ∧
    (∀ p ∈ cells, (install src cells).data[p.1]? = some p.2) ∧
    (∀ i : Nat, i ∉ cells.map Prod.fst → (install src cells).data[i]? = src.data[i]?) := by
  refine ⟨by exact Array.size_mapIdx, ?_, ?_⟩
  · intro p hp
    obtain ⟨lt, eq⟩ := h p hp
    unfold install
    rw [Array.getElem?_mapIdx, getElem?_pos src.data p.1 lt, eq]
    rfl
  · intro i hi
    unfold install
    rw [Array.getElem?_mapIdx, show (demands cells)[i]? = none from
      Std.HashMap.getElem?_ofList_of_contains_eq_false (by simpa using hi)]
    cases src.data[i]? <;> rfl

/-- All string readers contribute their incumbent-address spelling, including the first NUL. -/
def requirements (src old newName path : ByteArray) : Except String Cells := do
  let v ← image src
  let refs ← Image.references v src
  unless refs.any (fun r => (Operand.role (Reference.toOperand r)) == .dynamic 29) && !cacheMarker src do
    throw "requires existing RUNPATH and no persistent loader cache"
  let want := setSearchPath false path ∘ replaceNeeded [(old,newName)]
  let ws ← refs.mapM fun r => do
    let op := Reference.toOperand r
    let original := (Operand.role op, Reference.name r)
    let (role,name) := want original
    unless role == original.1 && name.size == original.2.size && !name.data.contains 0 do
      throw "requires unchanged roles and equal-width NUL-free spellings"
    return ((Image.strtab v).file.pos + Operand.index op, name.push 0)
  let cells := ws.flatMap fun (start,bytes) => bytes.data.toList.mapIdx fun i b => (start+i,b)
  let (_,spans) ← Image.placementReads v src
  let tables ← readDirectory src
  let structural := (geometryQuery tables).run.spans src ++ (Image.operandQuery v src.size).run.spans src
  unless preserves src (Image.metadata v ++ structural ++ spans) ws do
    throw "changed byte retained by another reader"
  return cells

def derive (src old newName path : ByteArray) : Except String ByteArray := do
  let cells ← requirements src old newName path
  if Compatible src cells then return install src cells
  else throw "incompatible incumbent string bytes"

theorem derive_of_original {src old newName path cells}
    (original : requirements src old newName path = .ok cells) (fits : Compatible src cells) :
    derive src old newName path = .ok (install src cells) := by
  simp [derive, original, fits, bind, Except.bind, pure, Except.pure]
end FixedSpelling
