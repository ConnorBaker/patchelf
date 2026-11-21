import Transport
import FromFile
import DecodedFrame
open Patchelf Patchelf.Elf Patchelf.CLI OrderedRetag
namespace RetagValidity

/-- The header tables carry owners. Other file-backed section contents must survive the tag write.
A zero-width payload can start within the tag word. NOBITS has no payload to read. -/
structure Support (src : ByteArray) (pos : Nat) (h : ElfHeader) (ss : Array SectionHeader) (di : Nat) : Prop where
  fits : pos+8 ≤ src.size
  head : Away src pos 0 64
  programs : ∀ j : Fin h.phnum.toNat, Away src pos (h.phoff.val+j.val*56) 56
  sections : ∀ j : Fin h.shnum.toNat, Away src pos (h.shoff.val+j.val*64) 64
  data : ∀ j : Fin ss.size, j.val ≠ di → let s := ss[j]
    s.type ≠ Layout.ShType.SHT_NOBITS → s.size.val = 0 ∨ Away src pos s.offset.val s.size.val

private theorem selectedContent (e : ElfFile) (idx : e.dynamicIdx = some di)
    (inside : di < e.sections.size) (rows : e.dynamic = some ds) :
    e.sections[di].content = .dynamic ds := by
  unfold ElfFile.dynamic at rows
  rw [idx] at rows
  simp only [ElfFile.contentAt,Option.bind_some,dif_pos inside] at rows
  split at rows <;> simp_all

private def fromRows (b : ByteArray) (h : ElfHeader) (hs : Array SectionHeader) :=
  ElfFile.mk h (Decode.decodePhdrs b h.phoff.val h.phnum.toNat) (sectionsFromShdrs b hs)

private theorem image_eq (b : ByteArray) (h : ElfHeader) (ss : Array SectionHeader)
    (head : Parse.parseHeader b = .ok h) (sections : Decode.decodeShdrs b h.shoff.val h.shnum.toNat = ss) :
    parseImage b = .ok (fromRows b h ss) := by
  unfold parseImage
  rw [head]
  simp [Bind.bind,Except.bind,Pure.pure,Except.pure,fromRows,sections]

/-- Compose a predicted target row read with the original byte support of every other typed view. -/
theorem canonical {src : ByteArray} {pos di : Nat} {h : ElfHeader} {ss : Array SectionHeader}
    {e f : ElfFile} {next : Array DynEntry} (s : Support src pos h ss di)
    (head : Parse.parseHeader src = .ok h) (sections : Decode.decodeShdrs src h.shoff.val h.shnum.toNat = ss)
    (srcImage : parseImage src = .ok e) (bound : di < e.sections.size)
    (fresh : parseImage (Encoder.splice src pos (Writer.writeU64 15)) = .ok f)
    (idx : f.dynamicIdx = some di) (rows : f.dynamic = some next) :
    f = e.updateSectionContent di (.dynamic next) := by
  let out := Encoder.splice src pos (Writer.writeU64 15)
  have sz : out.size = src.size := Encoder.splice_size ..
  have win := fun a k => extract_frame src pos a k s.fits
  have hh := (Parse.header_frame sz (win 0 64 s.head)).trans head
  have sh := (sectionFrame out src h fun j => ⟨sz ▸ (s.sections j).1,(s.sections j).1,win _ _ (s.sections j)⟩).trans sections
  have both : Decode.decodePhdrs out h.phoff.val h.phnum.toNat = Decode.decodePhdrs src h.phoff.val h.phnum.toNat := by
    apply Array.ext (by simp)
    intro j hj _
    let k : Fin h.phnum.toNat := ⟨j,by simpa using hj⟩
    have w := s.programs k
    rw [Decode.decodePhdrs_getElem,Decode.decodePhdrs_getElem,decodePhdr_eq_slice _ _ (sz ▸ w.1),decodePhdr_eq_slice src _ w.1]
    exact congrArg (fun b => Decode.decodePhdr b 0) (win _ _ w)
  have se := Except.ok.inj ((image_eq src h ss head sections).symm.trans srcImage)
  have fe := Except.ok.inj ((image_eq out h ss hh sh).symm.trans fresh)
  subst e; subst f
  have size : (fromRows out h ss).sections.size = ss.size := by simp [fromRows,sectionsFromShdrs]
  have atDi : di < ss.size := by simpa [fromRows,sectionsFromShdrs] using bound
  have target := selectedContent _ idx (by omega) rows
  have eq : (fromRows out h ss).sections =
      ((fromRows src h ss).updateSectionContent di (.dynamic next)).sections := by
    apply Array.ext (by simp [fromRows,sectionsFromShdrs])
    intro j hj ht
    have sb : j < ss.size := by simpa [fromRows,sectionsFromShdrs] using hj
    by_cases selected : j = di
    · subst j
      rw [ElfFile.updateSectionContent_getElem_self _ _ _ bound ht]
      simp [fromRows,sectionsFromShdrs,sectionFromShdr] at target ⊢
      exact target
    · rw [ElfFile.updateSectionContent_getElem_ne _ _ _ _ (by simpa [fromRows,sectionsFromShdrs] using sb) selected ht]
      simp [fromRows,sectionsFromShdrs,sectionFromShdr]
      apply Patchelf.Research.ProductionInsertion.decodeSectionContent_frame _ _ _ _ rfl rfl
      intro live
      rcases s.data ⟨j,sb⟩ selected live with empty | apart
      · change ss[j].size.val = 0 at empty
        simp [Reader.readBytes,empty]
      · exact win _ _ apart
  cases hrep : (fromRows src h ss).updateSectionContent di (.dynamic next) with
  | mk hdr ph sec =>
    have hdrEq := congrArg ElfFile.header hrep
    have phEq := congrArg ElfFile.phdrs hrep
    simpa only [hrep] using (show fromRows out h ss = ⟨hdr,ph,sec⟩ by
      simp only [ElfFile.updateSectionContent_header,fromRows] at hdrEq
      simp only [ElfFile.updateSectionContent_phdrs,fromRows] at phEq
      rw [hrep] at eq
      change ElfFile.mk h _ _ = ElfFile.mk hdr ph sec
      exact congr (congr (congrArg ElfFile.mk hdrEq) (both.trans phEq)) eq)

end RetagValidity

namespace RetagValidity

theorem original_image {src : ByteArray} {pe : ParsedElf} (read : parse src = .ok pe) :
    parseImage src = .ok pe.elf := by
  cases a : parseImage src with
  | error err => simp [parse,a,Bind.bind,Except.bind] at read
  | ok e =>
    by_cases good : e.IsValid
    · simp [parse,a,good,Bind.bind,Except.bind,Pure.pure,Except.pure] at read
      rw [← read]
    · simp only [parse,a,Bind.bind,Except.bind,dif_neg good] at read
      repeat' first | split at read | contradiction

theorem validated {src : ByteArray} {pos di i : Nat} {h : ElfHeader} {ss : Array SectionHeader}
    {pe : ParsedElf} {f : ElfFile} {dyn : Array DynEntry} {ds : StringTable}
    (s : Support src pos h ss di) (head : Parse.parseHeader src = .ok h)
    (sections : Decode.decodeShdrs src h.shoff.val h.shnum.toNat = ss)
    (parsed : parse src = .ok pe) (baseIdx : pe.elf.dynamicIdx = some di) (pool : pe.elf.dynstr = some ds)
    (baseRows : pe.elf.dynamic = some dyn) (bound : di < pe.elf.sections.size)
    (inside : i < dyn.size) (chosen : dyn[i].tag = .runpath)
    (layout : layoutAlreadyValid pe.elf = true) (it : pe.elf.ptInterpAgreement) (dy : pe.elf.ptDynamicAgreement)
    (pg : pe.elf.segmentCongruence) (load : pe.elf.sectionFileInSomePtLoad)
    (im : parseImage (Encoder.splice src pos (Writer.writeU64 15)) = .ok f)
    (idx : f.dynamicIdx = some di) (rs : f.dynamic = some (rowsAfter dyn i)) :
    let out := Encoder.splice src pos (Writer.writeU64 15)
    ∃ checked : ParsedElf, parse out = .ok checked ∧ checked.elf = f ∧ validateBytes out = .ok () := by
  have eq := canonical s head sections (original_image parsed) bound im idx rs
  obtain ⟨valid,check⟩ := source_checked pe.elf pe.isValid ds dyn di i pool baseRows baseIdx bound inside chosen layout it dy pg load
  rw [←eq] at valid check
  have parsedOut : parse (Encoder.splice src pos (Writer.writeU64 15)) = .ok ⟨f,valid⟩ := by
    simp [parse,im,valid,Bind.bind,Except.bind,Pure.pure,Except.pure]
  exact ⟨⟨f,valid⟩,parsedOut,rfl,by simp [validateBytes,parsedOut,check]⟩

end RetagValidity
