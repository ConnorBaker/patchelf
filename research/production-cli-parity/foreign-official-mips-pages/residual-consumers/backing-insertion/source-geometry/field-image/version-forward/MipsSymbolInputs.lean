import SuccessSteps
import WorldRole
open Patchelf Elf ClassView Fields Fields.Columns MappedVersym
namespace Fields.VersionGrowth

abbrev Read := Nat → Nat → Except String ByteArray
theorem hashForward (f : Format) (a b : Read) (va n lim : Nat)
    (ok : ∀ x k, Preserves (a x k) (b x k)) : Preserves (sysvLookup f a va n lim) (sysvLookup f b va n lim) := by
  unfold sysvLookup
  apply seq (ok _ _); intro heads
  apply seq
  · apply loop; intro i state
    apply seq
    · apply loop; intro j inner
      dsimp only
      split
      · exact same _
      · simp only [pure_bind]
        apply seq (same _); intro
        dsimp only
        split
        · exact same _
        · skip
          apply seq (ok _ _); intro
          exact same _
    · intro; exact same _
  · intro; exact same _

def symbolValues (f : Format) (bytes : Nat) (read : Read) (data poolBytes : ByteArray)
    (stride count : Nat) := (do
  let pool := StringTable.mk poolBytes
  let mut names := #[]
  let mut objects := #[]
  let mut visited : Std.HashMap (Nat × Nat) Unit := {}
  let mut budget := bytes
  for i in [:count] do
    let field := f.field data f.symbol (i*stride)
    let off := field .name
    let some name := pool.lookup off | throw "invalid dynamic symbol name"
    names := names.push (if off == 0 && name.isEmpty then none else some name)
    let size := field .fileSize
    if field .info % 16 == 1 && field .link != 0 && size != 0 then
      let va := field .value
      need (field .link < 0xff00 && va+size ≤ 2^32) "unsupported mapped dynamic object extent"
      unless visited.contains (va,size) do
        need (size ≤ budget) "mapped dynamic object reads exceed file-size budget"
        objects := objects.push (⟨va,size⟩, ← read va size)
        visited := visited.insert (va,size) ()
        budget := budget-size
  return (names, objects) : Except String (Array (Option ByteArray) × Array (Span × ByteArray)))

theorem valuesForward (f : Format) (bytes : Nat) (a b : Read) (data pool : ByteArray) (stride count : Nat)
    (ok : ∀ x k, Preserves (a x k) (b x k)) :
    Preserves (symbolValues f bytes a data pool stride count) (symbolValues f bytes b data pool stride count) := by
  unfold symbolValues
  apply seq
  · apply loop; intro i state
    dsimp only
    split
    · split
      · apply seq (same _); intro
        simp only [pure_bind]
        split
        · exact same _
        · apply seq (same _); intro
          skip
          apply seq (ok _ _); intro
          exact same _
      · exact same _
    · exact same _
  · intro; exact same _

end Fields.VersionGrowth
