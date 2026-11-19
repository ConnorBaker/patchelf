import TypedTables
import TypedPublication

namespace Patchelf.Research.TypedTables
open Elf ProductionRemoval ProductionInsertion SourceStage

private theorem sectionAt (bs : ByteArray) (h : ElfHeader) (i : Nat)
    (hi : i < (sourceFile bs h).sections.size) :
    (sourceFile bs h).sections[i] =
    sectionFromShdr bs (Decode.decodeShdr bs (h.shoff.val+i*64)) := by
  simp only [sectionsFromShdrs,Array.getElem_map,Decode.decodeShdrs_getElem]

theorem Tables.placement (t : Tables p src dst h) (g : Growth (sourceFile src h))
    (w : PayloadRows (sourceFile src h) (sourceFile dst h) g q rows)
    (pool : p.ds = g.pool.val) (off : p.off = g.pos) (owner : p.load = g.owner.val)
    (size : p.loadSize = (sourceFile src h).phdrs[g.owner].filesz.val + g.extra)
    (backed : (sourceFile src h).phdrs[g.owner].memsz = (sourceFile src h).phdrs[g.owner].filesz) :
    w.Placement := by
  have sectionBound (i : Fin (sourceFile src h).sections.size) : i.val < h.shnum.toNat := by
    simpa only [sourceFile,sectionsFromShdrs,Array.size_map,Decode.decodeShdrs_size] using i.isLt
  refine ⟨?_,?_,?_⟩
  · intro i
    rw [sectionAt,show (sourceFile src h).sections[i] = _ from sectionAt src h i.val i.isLt,t.shdr i.val (sectionBound i)]
    by_cases own : i.val = p.ds <;> simp [shAfter,own,sectionFromShdr]
  · intro i
    rw [sectionAt,show (sourceFile src h).sections[i] = _ from sectionAt src h i.val i.isLt,t.shdr i.val (sectionBound i)]
    by_cases own : i = g.pool
    · simp [shAfter,own,pool,off,sectionFromShdr]
    · have ne : i.val ≠ p.ds := fun eq => own (Fin.ext (eq.trans pool))
      simp [shAfter,own,ne,sectionFromShdr]
  · intro j
    have ph (b : ByteArray) (k : Nat) (hk : k < (sourceFile b h).phdrs.size) :
        (sourceFile b h).phdrs[k] = Decode.decodePhdr b (h.phoff.val+k*56) := Decode.decodePhdrs_getElem ..
    have hj : j.val < h.phnum.toNat := by
      simpa only [sourceFile,Decode.decodePhdrs_size] using j.isLt
    rw [ph,t.phdr j.val hj,← ph src j.val j.isLt]
    by_cases own : j = g.owner
    · subst j
      simp [phAfter,owner,size]
      exact congrArg (fun x => x.val) backed.symm
    · have ne : j.val ≠ p.load := fun eq => own (Fin.ext (eq.trans owner))
      simp [phAfter,own,ne]

end Patchelf.Research.TypedTables
