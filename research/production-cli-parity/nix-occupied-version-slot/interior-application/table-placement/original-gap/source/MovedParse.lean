import Patchelf.Elf.ByteRoundtrip
open Patchelf.Elf Patchelf.Elf.Encoder
namespace VersionSupport.MovedParse
private def requireFact (msg : String) (p : Prop) [Decidable p] : Except String (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error msg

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


theorem reopen (t : ElfFile) (valid : t.IsValid) (pre : EncodePreconditions t) :
    parse (encodeBody t) = .ok ⟨t,valid⟩ := by
  have eq : encode t = encodeBody t := by
    simp only [encode_eq,pre.syncOk,prepLayoutForEncode_of_layoutAlreadyValid pre.layoutOk]
  rw [←eq]
  exact parse_encode_roundtrip ⟨t,valid⟩ pre

def qualified (t : ElfFile) : Except String {p : ParsedElf // p.elf = t ∧ parse (encodeBody t) = .ok p} := do
  let ⟨ok⟩ ← requireFact "planned ELF validity" t.IsValid
  let ⟨sync⟩ ← requireFact "planned DT_STRSZ" t.dynStrszCoherent
  let ⟨apart⟩ ← requireFact "planned write overlap" t.spliceRegionsDisjoint
  let ⟨pre⟩ ← encoding? t (syncDtStrszInFile_eq_id t sync) apart
  return ⟨⟨t,ok⟩,rfl,reopen t ok pre⟩
end VersionSupport.MovedParse
#print axioms VersionSupport.MovedParse.qualified
