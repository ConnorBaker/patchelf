import Patchelf.Elf.PathProgramReads

namespace Patchelf.Elf.InterpreterSelection

/-- Source-only selection of the existing section mover, characterized by the
    elected opaque byte overlaps. The test does not inspect an emitted file. -/
theorem mask_iff (hidx : e.interpIdx = some i) (hs : e.sections[i]? = some s) :
    (interpreterMove input e path).isSome = true ↔
      ∃ r ∈ interpreterProgramReads input e path, r.conflicts s.offset.val (path.push 0) = true := by
  simp [interpreterMove, hidx, hs, -Array.any_eq_true, Array.any_eq_true', apply_ite]

theorem oldPathReads (input : ByteArray) (e : ElfFile) :
    pathProgramReads input e = Id.run (do
      let some pool := e.dynstrIdx.bind (e.sections[·]?) | return #[]
      let mut reads := #[]
      for h : i in [:e.phdrs.size] do
        let p := e.phdrs[i]
        let lo := p.offset.val
        let hi := lo + p.filesz.val
        if hasProgramPayload p && lo < pool.offset.val + pool.encodedSize && pool.offset.val < hi then
          reads := reads.push ⟨i, p, input.toByteSlice lo hi, Thunk.mk fun _ => payloadMapping e p, programReadRole input e p⟩
      return reads) := rfl

#print axioms mask_iff
#print axioms oldPathReads

end Patchelf.Elf.InterpreterSelection
