import SourceCacheModel
import Patchelf.Elf.ByteRoundtrip
namespace Patchelf.Research.NeededPublic.CacheProjection
open Elf Elf.Layout Elf.Encoder
deriving instance DecidableEq for DynEntry, Symbol, StringTable, SectionContent, Section
deriving instance DecidableEq for ElfIdent, ElfHeader, ProgramHeader, ElfFile

private def NodeFits (e : ElfFile) : Prop :=
  ∀ p ∈ e.phdrs, p.offset.val < UInt64.size ∧ p.vaddr.val < UInt64.size ∧
    p.paddr.val < UInt64.size ∧ p.filesz.val < UInt64.size ∧ p.memsz.val < UInt64.size ∧ p.align.val < UInt64.size

private def SecFits (e : ElfFile) : Prop :=
  ∀ s ∈ e.sections, s.shdrSize < UInt64.size ∧ s.addr.val < UInt64.size ∧ s.offset.val < UInt64.size ∧
    s.addralign.val < UInt64.size ∧ s.entsize.val < UInt64.size ∧ (s.type = ShType.SHT_NULL → s.encodedSize = 0)

private instance (e : ElfFile) : Decidable (NodeFits e) := by unfold NodeFits; infer_instance
private instance (e : ElfFile) : Decidable (SecFits e) := by unfold SecFits; infer_instance

def pre (e : ElfFile) : Except String (PLift (EncodePreconditions e)) := do
  if sync : syncDtStrszInFile e = e then
    if room : e.spliceRegionsDisjoint then
      if size : e.header.ident.head.size = 7 then
        if ident : e.header.ident.head[0]'(by omega) = 0x7f ∧ e.header.ident.head[1]'(by omega) = 0x45 ∧
            e.header.ident.head[2]'(by omega) = 0x4c ∧ e.header.ident.head[3]'(by omega) = 0x46 ∧
            e.header.ident.head[4]'(by omega) = 2 ∧ e.header.ident.head[5]'(by omega) = 1 then
          if hdr : e.header.entry.val < UInt64.size ∧ e.header.phoff.val < UInt64.size ∧ e.header.shoff.val < UInt64.size then
            if ph : NodeFits e then
              if sh : SecFits e then
                return ⟨sync,room,⟨size,ident.1,ident.2.1,ident.2.2.1,ident.2.2.2.1,ident.2.2.2.2.1,ident.2.2.2.2.2⟩,
                  fun i hi => (sh _ (Array.getElem_mem hi)).1, by
                    intro i hi k
                    have zero := (sh _ (Array.getElem_mem hi)).2.2.2.2.2 k
                    generalize eq : e.sections[i] = sec at *
                    cases sec with | mk _ _ _ _ _ _ _ _ content =>
                      cases content <;> simp_all [Section.type,SectionContent.type,Section.encodedSize] <;> first | decide | exact (by decide : ¬ _ ) k
                    ,hdr.1,hdr.2.1,hdr.2.2,fun i hi => ph _ (Array.getElem_mem hi),
                  fun i hi => by
                    obtain ⟨_,ad,off,al,ent,_⟩ := sh _ (Array.getElem_mem hi)
                    exact ⟨ad,off,al,ent⟩⟩
  throw "projected ELF fails encoder preconditions"
theorem pre_complete (h : EncodePreconditions e) : ∃ w, pre e = .ok w := by
  have ph : NodeFits e := by
    intro p mem
    obtain ⟨i,hi,rfl⟩ := Array.getElem_of_mem mem
    exact h.phdrFit i hi
  have sh : SecFits e := by
    intro s mem
    obtain ⟨i,hi,rfl⟩ := Array.getElem_of_mem mem
    obtain ⟨ad,off,al,ent⟩ := h.shdrFit i hi
    refine ⟨h.sizeFit i hi,ad,off,al,ent,?_⟩
    intro k
    obtain ⟨ty,hOk,bs,c,len⟩ := h.nullEmpty i hi k
    simpa [Section.encodedSize,c] using len
  have ix := h.identValid
  unfold pre
  simp only [dif_pos h.syncOk, dif_pos h.spliceDisjoint, dif_pos ix.head_size,
    ix.byte0,ix.byte1,ix.byte2,ix.byte3,ix.classByte,ix.dataByte,
    ElfClass.encode,ElfData.encode,and_self,dif_pos True.intro,
    dif_pos (And.intro h.headerFit_entry (And.intro h.headerFit_phoff h.headerFit_shoff)),
    dif_pos ph,dif_pos sh]
  exact ⟨_,rfl⟩

def realize (src : ParsedElf) (i : Nat) (note : Section) :
    Except String {out : ByteArray // ∃ p, parse out = .ok p ∧ p.elf = project src.elf i note} := do
  let e := project src.elf i note
  if valid : e.IsValid then
    let ⟨ready⟩ ← pre e
    return ⟨encode e,⟨⟨e,valid⟩,parse_encode_roundtrip ⟨e,valid⟩ ready,rfl⟩⟩
  throw "projected ELF is invalid"

theorem realize_useful (src : ParsedElf) (i : Nat) (note : Section)
    (valid : (project src.elf i note).IsValid) (resources : EncodePreconditions (project src.elf i note)) :
    ∃ r, realize src i note = .ok r ∧ r.val = encode (project src.elf i note) := by
  obtain ⟨⟨h⟩,ready⟩ := pre_complete resources
  unfold realize
  simp only [dif_pos valid,ready]
  exact ⟨_,rfl,rfl⟩

end Patchelf.Research.NeededPublic.CacheProjection
