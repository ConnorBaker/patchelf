import Numeric
open Editor Header Dynamic Numeric
open private Image image Row Image.strtab Image.pool Image.operands from Editor.Dynamic
open private fixture fields little windows from Numeric
open private withPool from Reader
deriving instance DecidableEq for Area, Entry, Row, Image, Format

private def sourceTest (neighbor : Bool) (nameAt : Nat → Nat) (b : ByteArray) : Bool := (fields neighbor nameAt).all fun ((p,w),v) => (little.read b p w).toOption == some v

private theorem sourceProof {neighbor : Bool} {nameAt : Nat → Nat} (b : ByteArray) (fmt : format b = little) (yes : sourceTest neighbor nameAt b = true) : SourceWords neighbor nameAt b := by
  refine ⟨fmt,?_⟩
  intro p w n found
  obtain ⟨as,bs,h,_⟩ := List.lookup_eq_some_iff.mp found
  have member : ((p,w),n) ∈ fields neighbor nameAt := by simp [h]
  have h := List.all_eq_true.mp yes _ member
  simp only [beq_iff_eq] at h
  cases h' : little.read b p w <;> simp_all [Except.toOption]

def Numeric.certificate (neighbor : Bool) (v : Image) (src : ByteArray) (ws : Writes) :
    Option { _unit : Unit // ∀ pool, Image.operands (withPool v pool) (emit src ws) = Image.operands v src } := do
  let nameAt (p : Nat) := ((little.read src p 4).toOption).getD 0
  if shape : withPool v .empty = fixture neighbor then
    if fmt : format src = little then
      if words : sourceTest neighbor nameAt src then
        if safe : preserves src (windows neighbor nameAt) ws = true ∧ ∀ a ∈ windows neighbor nameAt, a.stop ≤ src.size then
          return ⟨(),fun pool => Numeric.transport ws pool shape (sourceProof src fmt words) safe⟩
  none
