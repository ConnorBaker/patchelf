import GapOldExtentMapping
namespace ElfDenotation.GapZeroEndpoint
open Growth Growth.FormatSpec NameOnly.RuntimeCore SharedLoadGeometry GapExpectedPrograms MappedGrowth

/-- Query-local zero-width condition; no universal ban on empty extents. -/
theorem zero_endpoint_condition (rx rw : Program) (poolSize dynSize address : Nat)
    (room : dynSize ≤ rw.address.val)
    (lowWidth : rw.address.val-dynSize < 256^8)
    (rxWidth : rx.fileSize.val+poolSize < 256^8)
    (rwWidth : rw.fileSize.val+dynSize < 256^8) :
    (missesGrowth rx {rx with fileSize := word (rx.fileSize.val+poolSize)} address 0 ∧
     missesGrowth rw {rw with address := word (rw.address.val-dynSize), fileSize := word (rw.fileSize.val+dynSize)} address 0) ↔
    (¬ (rx.address.val+rx.fileSize.val < address ∧ address ≤ rx.address.val+rx.fileSize.val+poolSize) ∧
     ¬ (rw.address.val-dynSize ≤ address ∧ address < rw.address.val)) := by
  simp only [missesGrowth,word_val _ lowWidth,word_val _ rxWidth,word_val _ rwWidth]
  omega

private def load (off address width : Nat) : Program :=
  ⟨⟨1,by decide⟩,⟨4,by decide⟩,word off,word address,word address,word width,word width,word 1⟩

/-- The new RX endpoint introduces an ambiguous empty query, despite disjoint old
half-open LOAD ranges. A positive query at the same address still selects the old LOAD. -/
theorem endpoint_alias_control :
    ElfDenotation.mapped (segments [load 0 0 10,load 100 20 10]) 20 0 = .ok 100 ∧
    ElfDenotation.mapped (segments [load 0 0 20,load 100 20 10]) 20 0 ≠ .ok 100 ∧
    ElfDenotation.mapped (segments [load 0 0 20,load 100 20 10]) 20 1 = .ok 100 := by decide
end ElfDenotation.GapZeroEndpoint
