import Patchelf.Elf.StackPlacement

namespace Patchelf.Elf.ProgramTablePlacement
open Layout

/-- A source-checked interior coordinate realizes the demanded little-endian
    header observations and gives the PHDR declaration its exact new extent. -/
theorem interior_proposal
    (rows : Array ProgramHeader) (len base page index step : Nat)
    (access : UInt32) (owner : ProgramHeader) (reads : List (Nat × UInt8))
    (load : owner.type = PhType.PT_LOAD) (flags : owner.flags = access)
    (file : owner.filesz.val ≠ 0) (mem : owner.filesz = owner.memsz)
    (affine : owner.vaddr.val = base+owner.offset.val) :
    let endOff := owner.offset.val + owner.filesz.val
    let off := roundUp endOff 8 + 8*step
    let addr := base+off
    let stop := off+len
    let mappedEnd := owner.vaddr.val+owner.memsz.val
    (accessStable rows access page addr (addr+len)) →
    addr+len ≤ roundUp mappedEnd 4096 → addr+len ≤ 2^64 → stop ≤ 2^64 →
    stop-owner.offset.val < 2^64 → owner.paddr.val+(off-owner.offset.val)+len ≤ 2^64 →
    (∀ h ∈ rows.zipIdx, clear endOff stop h.1.offset.val h.1.filesz.val ∧
      (h.1.type = PhType.PT_LOAD → clear mappedEnd (addr+len) h.1.vaddr.val h.1.memsz.val) ∧
      (h.2 = index ∨ pageDisjoint page addr (addr+len) h.1 ∨
       (h.1.flags = access ∧ h.1.filesz.val ≠ 0 ∧ addr+len ≤ h.1.vaddr.val ∧
        h.1.vaddr.val = base+h.1.offset.val))) →
    (∀ r ∈ reads, (off >>> (8*r.1)).toUInt8 = r.2) →
    ∃ p, proposeTable rows len base page access (owner,index) (some (8*step)) = some p ∧
      p.offset.val = off ∧ p.phdrs.size = rows.size ∧
      ClassView.acceptsStartupOffset reads p.offset.val ∧
      ∀ i (hi : i < rows.size), rows[i].type = PhType.PT_PHDR →
        ∃ g, p.phdrs[i]? = some g ∧ g.offset.val = off ∧ g.vaddr.val = addr ∧
          g.filesz.val = len ∧ g.memsz.val = len := by
  dsimp only
  intro accessOK inPage vaFits offFits sizeFits phyFits free byte
  simp only [← mem, affine] at inPage free
  simp [proposeTable, guard, load, flags, ← mem, affine, file, accessOK, inPage, vaFits,
    offFits, sizeFits, phyFits, ClassView.acceptsStartupOffset]
  split
  · simp
    constructor
    · exact fun x y hx => byte (x,y) hx
    · intro i hi kind
      simp [hi,kind]
  · rename_i no
    exfalso; apply no
    rw [← Array.size_zipIdx (xs := rows) (k := 0)]
    rw [Array.all_eq_true_iff_forall_mem]
    intro (h,i) hmem
    have hh := free (h,i) hmem
    by_cases isLoad : h.type = PhType.PT_LOAD <;>
      simpa [isLoad,and_assoc,or_assoc] using hh
end Patchelf.Elf.ProgramTablePlacement
#print axioms Patchelf.Elf.ProgramTablePlacement.interior_proposal
