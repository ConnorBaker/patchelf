import SourceCertificate
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.Encoder
namespace FirstStage

def nullByteCount (c : SectionContent) := match c with | .raw _ _ bs => bs.size | _ => 0

private theorem nullEmpty (c : SectionContent) (kind : c.type = Layout.ShType.SHT_NULL)
    (zero : nullByteCount c = 0) : ∃ ty hOk bs, c = .raw ty hOk bs ∧ bs.size = 0 := by
  cases c <;> first | exact ⟨_,_,_,rfl,zero⟩ | simp [SectionContent.type] at kind
  all_goals exfalso; revert kind; decide

def encoding? (t : ElfFile) (sync : syncDtStrszInFile t = t) (sep : t.spliceRegionsDisjoint) :
    Except String (PLift (EncodePreconditions t)) := do
  let hd := t.header.ident.head
  let ⟨len⟩ ← requireFact "ident width" (hd.size = 7)
  let ⟨id⟩ ← requireFact "ident" (hd[0]'(by omega) = 127 ∧ hd[1]'(by omega) = 69 ∧
    hd[2]'(by omega) = 76 ∧ hd[3]'(by omega) = 70 ∧ hd[4]'(by omega) = 2 ∧ hd[5]'(by omega) = 1)
  let ⟨h⟩ ← requireFact "header widths" (t.header.entry.val < UInt64.size ∧ t.header.phoff.val < UInt64.size ∧ t.header.shoff.val < UInt64.size)
  let ⟨p⟩ ← requireFact "program widths" (∀ i : Fin t.phdrs.size, let s := t.phdrs[i]
    s.offset.val < UInt64.size ∧ s.vaddr.val < UInt64.size ∧ s.paddr.val < UInt64.size ∧
    s.filesz.val < UInt64.size ∧ s.memsz.val < UInt64.size ∧ s.align.val < UInt64.size)
  let ⟨q⟩ ← requireFact "section widths" (∀ i : Fin t.sections.size, let s := t.sections[i]
    s.shdrSize < UInt64.size ∧ s.addr.val < UInt64.size ∧ s.offset.val < UInt64.size ∧ s.addralign.val < UInt64.size ∧ s.entsize.val < UInt64.size)
  let ⟨n⟩ ← requireFact "null section data" (∀ i : Fin t.sections.size, t.sections[i].type = Layout.ShType.SHT_NULL → nullByteCount t.sections[i].content = 0)
  return ⟨⟨sync,sep,⟨len,id.1,id.2.1,id.2.2.1,id.2.2.2.1,id.2.2.2.2.1,id.2.2.2.2.2⟩,
    fun i hi => (q ⟨i,hi⟩).1,fun i hi k => nullEmpty _ k (n ⟨i,hi⟩ k),h.1,h.2.1,h.2.2,
    fun i hi => p ⟨i,hi⟩,fun i hi => (q ⟨i,hi⟩).2⟩⟩

theorem normalEncoding (page : Option Nat) (src : ByteArray) (e edit : ElfFile) (ready : Direct src e edit) :
    let b := placed src e edit
    let t := syncDtStrszInFile b
    encodeEditWith page e edit (some src) = encode t := by
  intro b t
  have stable := syncDtStrszInFile_eq_id t (syncDtStrszInFile_establishes_dynStrszCoherent b ready.width)
  exact (direct_bytes _ _ _ _ ready.mask ready.fits).trans (by change encode b = encode t; simp [encode_eq,stable,t])

end FirstStage
#print axioms FirstStage.encoding?
