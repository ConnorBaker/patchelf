import Patchelf.Elf.Validate
import MovedParse
open Patchelf Elf Encoder Layout
namespace LayoutValidity

private theorem fileSize (s : Section) (nb : s.type≠ShType.SHT_NOBITS) : s.shdrSize=s.encodedSize := by
  cases h : s.content <;> simp_all [Section.shdrSize,Section.encodedSize,Section.type,SectionContent.type]

private theorem support (t : ElfFile) (apart : t.spliceRegionsDisjoint) :
    declaredSectionsDisjoint (t.sections.map toShdr) ∧
    declaredTableDisjoint t.header (t.sections.map toShdr) := by
  constructor
  · intro i hi j hj ne
    simp only [Array.getElem_map,toShdr]
    simp only [Array.size_map] at hi hj
    rcases apart.sections_disjoint i hi j hj ne with a|a|a|a|a
    · exact Or.inl a
    · exact Or.inr (Or.inl a)
    · exact Or.inr (Or.inr (Or.inl a))
    · exact Or.inr (Or.inr (Or.inr (Or.inl a)))
    · by_cases n : t.sections[i].type=ShType.SHT_NOBITS
      · exact Or.inl n
      by_cases m : t.sections[j].type=ShType.SHT_NOBITS
      · exact Or.inr (Or.inl m)
      right; right; right; right
      rw [fileSize _ n,fileSize _ m]
      rcases a with a|a <;> omega
  · intro i hi
    simp only [Array.getElem_map,toShdr,Array.size_map]
    simp only [Array.size_map] at hi
    rcases apart.shdr_sec_disjoint i hi with a|a|a
    · exact Or.inl a
    · exact Or.inr (Or.inl a)
    · by_cases n : t.sections[i].type=ShType.SHT_NOBITS
      · exact Or.inl n
      right; right; rw [fileSize _ n]
      rcases a with a|a <;> omega

private theorem bounds (t : ElfFile) :
    (t.sections.map toShdr).any (fun s => s.type != ShType.SHT_NULL && s.type != ShType.SHT_NOBITS &&
      s.size.val != 0 && encodedFileSize t < s.offset.val+s.size.val)=false := by
  rw [Array.any_eq_false]
  intro i hi
  simp only [Array.getElem_map]
  simp only [Array.size_map] at hi
  by_cases nb : t.sections[i].type=ShType.SHT_NOBITS
  · simp [toShdr,nb]
  by_cases nl : t.sections[i].type=ShType.SHT_NULL
  · simp [toShdr,nl]
  have max := section_end_le_encodedFileSize t i hi nb nl
  simp [toShdr,fileSize _ nb,Nat.not_lt_of_ge max]

private theorem covered (e : ElfFile) (cover : e.sectionFileInSomePtLoad) : firstOutOfLoadSection e = none := by
  rw [firstOutOfLoadSection,Nat.fold_eq_finRange_foldl]
  apply List.foldlRecOn (motive := (· = none)) _ _ rfl
  intro x hx i _
  simp [hx,cover i.val i.isLt]

theorem encoded (t : ElfFile) (valid : t.IsValid)
    (pre : EncodePreconditions t) (ip : t.ptInterpAgreement) (dyn : t.ptDynamicAgreement)
    (cong : t.segmentCongruence) (cover : t.sectionFileInSomePtLoad) : validateBytes (encodeBody t)=.ok () := by
  have rows := (decodeRoundtripWitness_of_preconditions t valid pre).shdrs_decode
  simp only [encode_eq,pre.syncOk,prepLayoutForEncode_of_layoutAlreadyValid pre.layoutOk] at rows
  obtain ⟨a,b⟩ := support t pre.spliceDisjoint
  unfold validateBytes validateImageSections
  rw [VersionSupport.MovedParse.reopen t valid pre]
  simp only [rows,encodeBody_size_eq,bounds]
  simp [validateElfFileWithSupport,valid,a,b,ip,dyn,cong,covered _ cover]

end LayoutValidity
