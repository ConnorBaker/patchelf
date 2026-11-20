import StaticReloc
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.Encoder Patchelf.CLI
namespace FirstStage

theorem emittedKind (page : Option Nat) (src : ByteArray) (e edit : ElfFile) (r : Direct src e edit) :
    let t := syncDtStrszInFile (placed src e edit); let v := electedView t
    let out := encodeEditWith page e edit (some src)
    ∀ i < v.segments.size, little.field out little.program (v.phBase i) .kind = plannedProgram t i .kind := by
  intro t v out i hi
  have stable := syncDtStrszInFile_eq_id t (syncDtStrszInFile_establishes_dynStrszCoherent _ r.width)
  have phdr := extract_encode_eq_phdrs_writer t stable r.fits r.separate
  have bound : i < t.phdrs.size := by simpa [v,electedView,rows] using hi
  have within : i*Layout.phdrSize + little.program.size ≤ t.phdrs.size*Layout.phdrSize := by
    change i*56+56 ≤ t.phdrs.size*56; omega
  change little.field out little.program (t.header.phoff.val+i*Layout.phdrSize) .kind = _
  rw [show out = encode t from normalEncoding page src e edit r,fieldExtract _ _ _ _ _ _ _ within,phdr]
  rfl

def nativeStep (page : Option Nat) (src : ByteArray) (pe : ParsedElf) (parsed : parse src = .ok pe)
    (edit : ElfFile) (r : Direct src pe.elf edit) :
    let out := encodeEditWith page pe.elf edit (some src)
    Except String ((p : ParsedElf) × PLift (parse out = .ok p ∧ validateBytes out = .ok () ∧
      (ProgramEditSource.ofInput src pe).step out true = .ok ⟨out,p,#[],none⟩)) := do
  let t := syncDtStrszInFile (placed src pe.elf edit)
  let out := encodeEditWith page pe.elf edit (some src)
  let ⟨p,proof⟩ ← structuredParse page src pe.elf edit r
  let ⟨reads⟩ ← requireFact "program consumers borrow pool" (pathProgramReads src pe.elf).isEmpty
  let ⟨absent⟩ ← requireFact "new direct DYNAMIC" (∀ i : Fin (electedView t).segments.size, plannedProgram t i .kind ≠ 2)
  match h : view src with
  | .error s => throw s
  | .ok v =>
    let ⟨fmt⟩ ← requireFact "source class" (v.format = little)
    let ⟨noOld⟩ ← requireFact "source runtime" ((v.dynamicExtents src v.pht.pos).isEmpty = true)
    let dst := elected page src pe.elf edit r.mask r.fits r.width r.separate r.geometry
    have newEmpty := noExtents (electedView t) out (fun i hi => fun eq => absent ⟨i,hi⟩ ((emittedKind page src pe.elf edit r i hi).symm.trans eq))
    have kept := keepsRelocs src out v (electedView t) h dst fmt rfl (Array.isEmpty_iff.mp noOld) newEmpty
    return ⟨p,⟨proof.down.1,proof.down.2,Patchelf.Research.StopStep.lifted _ _ _ _ parsed proof.down.1
      (Array.isEmpty_iff.mp reads) kept⟩⟩
end FirstStage
#print axioms FirstStage.nativeStep
