import ElfTheory.Addition
import ElfTheory.NeededPool

open ElfTheory.NeededPool
namespace OverlappingOperand

/-- The eight-byte word at 0 names byte 1 in the first pool. The four-byte
    word at 8 is also that spelling; its value names `a` in the second pool. -/
private def src : ByteArray := ⟨#[1,0,0,0,0,0,0,0,1,0,0,0,1,0,0,0,0,97,0,98,0]⟩
private def spelling : ByteArray := ⟨#[1]⟩
private def layout : Layout := { pool := ⟨16,5⟩, slots := [], frame := [] }
private def first : Family.Demand := ⟨(0,8), ⟨7,7⟩, id⟩
private def second (name : ByteArray) : Family.Demand := ⟨(8,4), layout.pool, fun _ => name⟩

private def solve (name : ByteArray) :=
  Family.realize? src layout [first, second name] id ⟨0,0⟩ []

private def names (out : ByteArray) :=
  (readName out first.pool first.slot, readName out layout.pool (8,4))

set_option maxRecDepth 10000

example : ElfTheory.Addition.resident? src [] ⟨true,false⟩ 0 [first.pool.bytes src]
    (fun _ => spelling) = some 1 := by decide +kernel

example : names src = (some spelling, some "a".toUTF8) ∧ solve "a".toUTF8 = some src := by
  decide +kernel

example : solve "b".toUTF8 = some ((src.set! 0 5).set! 8 3) ∧
    (solve "b".toUTF8).map names = some (some spelling, some "b".toUTF8) := by decide +kernel

end OverlappingOperand
