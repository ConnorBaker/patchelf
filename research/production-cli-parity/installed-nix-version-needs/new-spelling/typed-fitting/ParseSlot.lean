import ValidSlot
import PoolModel
import MovedParse
open Patchelf.Elf Patchelf.Elf.Encoder Patchelf.Elf.StoredNeeded Patchelf.CLI
namespace Patchelf.Research.FittingSlot

theorem SourceSize.splice (q : SourceSize e i p.bytes.size) (s : e.spliceRegionsDisjoint) :
    (putPool e i p).spliceRegionsDisjoint := by
  obtain ⟨sep,tail⟩ := (layoutAlreadyValid_iff _).mp (q.layout (layoutAlreadyValid_of_spliceRegionsDisjoint e s))
  refine ⟨sep,e.updateSectionContent_headerPhdrDisjoint _ _ s.hdr_phdr_disjoint,
    e.updateSectionContent_headerShdrDisjoint _ _ s.hdr_shdr_disjoint,
    e.updateSectionContent_phdrShdrDisjoint _ _ s.phdr_shdr_disjoint,?_,?_,tail⟩
  all_goals
    intro k hk
    have hb : k < e.sections.size := by simpa [putPool] using hk
    obtain ⟨ty,off,sz⟩ := q.shape k hb hk
    first
    | simpa only [ty,off,sz] using (show _ from s.hdr_sec_disjoint k hb)
    | simpa only [ty,off,sz,putPool,ElfFile.updateSectionContent_header,ElfFile.updateSectionContent_phdrs] using (show _ from s.phdr_sec_disjoint k hb)

theorem SourceSize.encoding (q : SourceSize e i p.bytes.size) (orig : e.dynstr = some old)
    (sz : old.bytes.size = p.bytes.size) (coh : e.dynStrszCoherent)
    (content : (e.sections[i]'q.inside).content = .strtab old) (pre : EncodePreconditions e) :
    EncodePreconditions (putPool e i p) := by
  have hdr := ElfFile.updateSectionContent_header e i (.strtab p)
  have ph := ElfFile.updateSectionContent_phdrs e i (.strtab p)
  refine ⟨q.sync orig sz coh,q.splice pre.spliceDisjoint,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · constructor <;> simp only [putPool,hdr]
    all_goals first | exact pre.identValid.head_size | exact pre.identValid.byte0 | exact pre.identValid.byte1
                    | exact pre.identValid.byte2 | exact pre.identValid.byte3 | exact pre.identValid.classByte | exact pre.identValid.dataByte
  case refine_4 => simpa only [putPool,hdr] using pre.headerFit_entry
  case refine_5 => simpa only [putPool,hdr] using pre.headerFit_phoff
  case refine_6 => simpa only [putPool,hdr] using pre.headerFit_shoff
  case refine_7 => simpa only [putPool,ph] using pre.phdrFit
  all_goals
    intro k hk
    have hb : k < e.sections.size := by simpa [putPool] using hk
    by_cases eq : k=i
    · subst eq
      rw [ElfFile.updateSectionContent_getElem_self _ _ _ hb hk]
      first
      | simpa [Section.shdrSize,Section.encodedSize,content,sz] using pre.sizeFit k hb
      | exact fun hn => False.elim ((by decide : Layout.ShType.SHT_STRTAB ≠ Layout.ShType.SHT_NULL) hn)
      | exact pre.shdrFit k hb
    · rw [ElfFile.updateSectionContent_getElem_ne _ _ _ _ hb eq hk]
      first | exact pre.sizeFit k hb | exact pre.nullEmpty k hb | exact pre.shdrFit k hb

theorem Wire.parse_valid (a : Accepted src text e mode) (w : Wire a) (v : OriginalValidation e)
    (pre : EncodePreconditions e) (initial : a.typed.dynstr.bytes[0]? = some 0) (spare : 0 < a.start) :
    ∃ pe, parse (emit src a.words) = .ok pe ∧ pe.elf =
      putPool e a.pool ⟨rewritePathRange a.typed.dynstr.bytes a.start a.stop text⟩ ∧
      validateBytes (emit src a.words) = .ok () := by
  let p : StringTable := ⟨rewritePathRange a.typed.dynstr.bytes a.start a.stop text⟩
  let t := putPool e a.pool p
  have sz : p.bytes.size = a.typed.dynstr.size :=
    VerdefPath.rewrite_size _ _ _ _ a.before.ordered a.before.bound a.before.fits
  have q : SourceSize e a.pool p.bytes.size := sz.symm ▸ a.before.pool
  have checks : validateElfFile t = .ok () := a.valid_fit v initial spare
  have valid : t.IsValid := by
    by_cases ok : t.IsValid
    · exact ok
    · simp [validateElfFile,ok] at checks
  have tpre := q.encoding a.before.templatePool sz.symm a.before.coherent w.content pre
  have body := VersionSupport.MovedParse.reopen t valid tpre
  have eq := Wire.modelBytes a w
  rw [eq] at body
  exact ⟨_,body,rfl,by simpa only [validateBytes,body] using checks⟩
end Patchelf.Research.FittingSlot
#print axioms Patchelf.Research.FittingSlot.Wire.parse_valid
