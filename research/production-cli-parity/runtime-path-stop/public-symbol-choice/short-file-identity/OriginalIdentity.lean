import Patchelf.CLI.Flags
open Patchelf.CLI Patchelf.Elf.ClassView

local instance : LawfulBEq ByteArray := byteArrayLawfulBEq

/-- The ordinary removal choice and its publication observation are both
satisfied by the original mapped path absence, even if a layout candidate fails. -/
theorem memory_identity (short : pathNameSource src = .error "unterminated dynamic table")
    (absent : memoryPathTags src = .ok (true,#[])) (candidate : Except String ByteArray) :
    (do let evidence ← removalEvidence src
        let out ← evidence.choose src candidate
        evidence.check src out
        return out) = .ok src := by
  have evidence : removalEvidence src = .ok .pathlessMemory := by
    unfold removalEvidence
    rw [short]
    simp only
    rw [pathlessMemory_of_source absent]
    rfl
  rw [evidence]
  change (do need (src == src) "memory-bounded path absence licenses only identity"
             pure src) = .ok src
  rw [show (src == src) = true from BEq.rfl]
  rfl
