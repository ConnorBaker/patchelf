import Patchelf.Elf.ClassDynamicRows
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded
namespace CountedStored

/-- The existing writer has an exact identity law for original bytes even
when several consumers claim overlapping storage. -/
theorem initialWrite (src : ByteArray) (words : Words) (reads : List Span)
    (h : Licensed src words reads)
    (bytes : Licensed src words [⟨0,src.size⟩]) :
    DynamicRows.write src words reads = .ok src := by
  have all := emit_read bytes (List.mem_singleton_self _)
  change (emit src words).extract 0 (0+src.size) = src.extract 0 (0+src.size) at all
  simp only [Nat.zero_add] at all
  calc
    DynamicRows.write src words reads = .ok (emit src words) := DynamicRows.write_useful h
    _ = .ok src := congrArg _ <| calc
      emit src words = (emit src words).extract 0 (emit src words).size := ByteArray.extract_zero_size.symm
      _ = src.extract 0 src.size := by simpa only [emit_size] using all
      _ = src := by simp

#print axioms initialWrite
end CountedStored
