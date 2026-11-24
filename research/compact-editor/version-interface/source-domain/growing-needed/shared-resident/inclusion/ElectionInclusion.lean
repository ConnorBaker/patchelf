import WheelStage
import NeededOperands
open Editor Header Dynamic Acquisition FileReading
open private Image Image.pool Image.references readings Reference Reference.toOperand Reference.name Operand Operand.role Operand.index Operand.width Operand.offset from Editor.Dynamic
open private idx role spelling from Resident
open private atIndex stored from Editor.StringPool

namespace Wheel
private theorem elected {pool : ByteArray} {i : Nat} {prior name : ByteArray}
    (old : StringPool.lookup pool i = .ok prior) (changed : prior ≠ name) :
    atIndex pool name i = none := by
  unfold atIndex
  split <;> rename_i h <;> rw [old] at h
  · cases h; simp [changed]

theorem chooseOnce {pool : ByteArray} {rep : Reference} {rs : List Reference} {new : ByteArray}
    (choice : rep ∈ rs) (different : spelling rep ≠ new)
    (original : ∀ r ∈ rs, StringPool.lookup pool (idx r) = .ok (spelling r))
    (finds : ∃ k, Resident.firstStored pool (idx rep) new = some k)
    (clean : 0 ∉ new.data) :
    let c := StringPool.internAt pool (idx rep) new clean
    c.bytes = pool ∧ ∀ r ∈ rs, spelling r ≠ new → Resident.firstStored pool (idx r) new = some c.index := by
  obtain ⟨k,hit⟩ := finds
  have absent := elected (original rep choice) different
  unfold Resident.firstStored at hit
  simp [absent] at hit
  cases hs : stored pool new with
  | none => simp [hs] at hit
  | some s =>
    simp [StringPool.internAt,absent,hs]
    intro r hr ch
    simp [Resident.firstStored,elected (original r hr) ch,hs]

end Wheel
