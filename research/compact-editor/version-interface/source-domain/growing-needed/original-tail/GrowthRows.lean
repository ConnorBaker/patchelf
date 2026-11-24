import GrowthFields
open Editor Header Dynamic FileReading
open private Row Row.tag Row.value Row.operand Image Image.load Image.strtab Image.pointer Image.length Image.pool Image.dynamic rowsAt locatedRows unique from Editor.Dynamic
open private scan_list from Editor.DynamicPrefixProof
namespace TailGrowth

private theorem atDirectory (out : ByteArray) (f : Format) (a : Area) (i : Nat)
    (bound : (i+1)*(2*f.width) ≤ a.len) :
    cellAt f (a.bytes out) i = cellAt f ((Area.mk (a.pos+i*(2*f.width)) (2*f.width)).bytes out) 0 := by
  simp [Nat.add_mul] at bound
  simp [cellAt,Area.bytes,Area.stop,ByteArray.extract_extract,Nat.add_mul,Nat.add_assoc,Nat.min_eq_left bound]

def proposal (oldPool oldName : ByteArray) (newAddress newSize newIndex : Nat) (r : WordRow) : WordRow :=
  (r.1, if r.1 == 5 then newAddress else if r.1 == 10 then newSize else
    if r.1 == 1 && (StringPool.lookup oldPool r.2).toOption == some oldName then newIndex else r.2)

/-- Retain every tag and the original first NULL. An operand comes from an
original retained field or a whole width store with a separated suffix. -/
def stopped (src : ByteArray) (ws : Writes) (v : Image) (old : ByteArray) (newSize newIndex : Nat) :
    Option {original : List WordRow // wordsIn (format src) ((Image.dynamic v).file.bytes src) = .ok original ∧
      rowsAt (format src) (Image.dynamic v).file
        ((Image.dynamic v).file.bytes (emit src ws)) = .ok (locatedRows (format src) (Image.dynamic v).file
          (original.dropLast.map (proposal (Image.pool v) old (Image.load v).file.stop newSize newIndex)))} := do
  let f := format src; let a := (Image.dynamic v).file; let stride := 2*f.width
  let ⟨original,was⟩ ← (witness (wordsIn f (a.bytes src))).toOption
  let xs := original.dropLast.map (proposal (Image.pool v) old (Image.load v).file.stop newSize newIndex)
  let some (0,term) := original.getLast? | none
  let slots := a.len/stride
  let ⟨extent,count,live,bounds⟩ ← verified (a.len = slots*stride ∧ xs.length < slots ∧
    (∀ r ∈ xs, r.1 ≠ 0) ∧ a.stop ≤ src.size)
  let checked := fun i (r : WordRow) => rootCell src ws f (a.pos+i*stride) r.1 r.2
  let ⟨all⟩ ← verified (∀ i ∈ List.range xs.length, (checked i xs[i]!).isSome = true)
  let ⟨endProof⟩ ← checked xs.length (0,term)
  let out := emit src ws
  have widths : ∀ j ≤ xs.length, (j+1)*stride ≤ a.len := by
    intro j hj; rw [extent]; exact Nat.mul_le_mul_right _ (by omega)
  have cells (j : Nat) (hj : j < xs.length) : cellAt f (a.bytes out) j = .ok xs[j] := by
    rw [atDirectory _ _ _ _ (widths j (by omega))]
    have H := ((checked j xs[j]!).get (all j (List.mem_range.mpr hj))).down
    simpa [checked,getElem!_pos xs j hj] using H
  have last : cellAt f (a.bytes out) xs.length = .ok (0,term) :=
    (atDirectory _ _ _ _ (widths _ (Nat.le_refl _))).trans endProof
  have fits := Nat.le_trans bounds (Fit.emit_grows src ws)
  have endFit : a.pos+a.len ≤ out.size := fits
  have len : (a.bytes out).size = slots*stride := by
    simpa only [Area.bytes,ByteArray.size_extract,Nat.min_eq_left endFit,Area.stop,Nat.add_sub_cancel_left] using extent
  have words : wordsIn f (a.bytes out) = .ok (xs++[(0,term)]) := by
    rw [words_of_scan _ _ _ len]
    exact scan_list _ _ xs _ _ 0 [] count live (by simpa using cells) (by simpa using last)
  return ⟨original,was,by change rowsAt f a (a.bytes out) = .ok (locatedRows f a xs); simp [rowsAt,words,bind,Except.bind]; rfl⟩
end TailGrowth
