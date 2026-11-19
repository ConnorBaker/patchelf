import Reparse
import Restore
import Patchelf.Elf.SectionOps
namespace Patchelf.Research.ProductionRemoval
open Elf CLI

structure TableSeparation (h : ElfHeader) (p w : Nat) : Prop where
  header : Apart 0 64 p w
  programs : Apart h.phoff.val (h.phnum.toNat*56) p w
  sections : Apart h.shoff.val (h.shnum.toNat*64) p w

/-- All three results read their own ELF bytes using the production decoders. -/
structure ReparsedTables (src dst : ByteArray) (h : ElfHeader) : Prop where
  header : Parse.parseHeader dst = .ok h
  programs : (sourceFile dst h).phdrs = (sourceFile src h).phdrs
  sections : Decode.decodeShdrs dst h.shoff.val h.shnum.toNat =
    Decode.decodeShdrs src h.shoff.val h.shnum.toNat

theorem reparse_tables (read : Parse.parseHeader src = .ok h) (f : SlotFrame src dst p w)
    (sep : TableSeparation h p w) : ReparsedTables src dst h := by
  obtain ⟨ph,sh⟩ := table_bounds read
  exact ⟨(f.parseHeader sep.header).trans read, f.programs ph sep.programs, f.sections sh sep.sections⟩

theorem ReparsedTables.dynamicIdx (r : ReparsedTables src dst h) :
    (sourceFile dst h).dynamicIdx = (sourceFile src h).dynamicIdx := by
  apply ElfFile.firstIdxWhereIn_congr
  · simp [sectionsFromShdrs, r.sections]
  · intro i hi hj
    simp [sectionsFromShdrs, r.sections]

theorem ReparsedTables.congruence (r : ReparsedTables src dst h) :
    (sourceFile dst h).segmentCongruence ↔ (sourceFile src h).segmentCongruence := by
  unfold ElfFile.segmentCongruence
  rw [r.programs]

private theorem selected_content (r : ReparsedTables src dst h)
    (idx : (sourceFile src h).dynamicIdx = some i)
    (decl : (Decode.decodeShdrs src h.shoff.val h.shnum.toNat)[i]? = some sh)
    (kind : sh.type = Layout.ShType.SHT_DYNAMIC) :
    (sourceFile dst h).dynamic = some (Decode.decodeDynamic dst sh.offset.val (sh.size.val/16)) := by
  have atSec : (sourceFile dst h).sections[i]? = some (sectionFromShdr dst sh) := by
    simp [sectionsFromShdrs,Array.getElem?_map,r.sections,decl]
  obtain ⟨hi,eq⟩ := Array.getElem?_eq_some_iff.mp atSec
  simp [ElfFile.dynamic, ElfFile.contentAt, r.dynamicIdx, idx, hi, eq, sectionFromShdr,
    decodeSectionContent,kind, Layout.dynEntrySize,
    show Layout.ShType.SHT_DYNAMIC ≠ Layout.ShType.SHT_NOBITS by decide,
    show Layout.ShType.SHT_DYNAMIC ≠ Layout.ShType.SHT_STRTAB by decide]

theorem removal_to_reparse (st : FlagFileState) (opts : Options) (h : ElfHeader)
    (header : Parse.parseHeader st.bytes = .ok h)
    (bound : st.parsed.elf = sourceFile st.bytes h)
    (i : Nat) (sh : SectionHeader) (p : ProgramHeader)
    (selected : st.parsed.elf.dynamicIdx = some i)
    (decl : (Decode.decodeShdrs st.bytes h.shoff.val h.shnum.toNat)[i]? = some sh)
    (kind : sh.type = Layout.ShType.SHT_DYNAMIC)
    (ph : st.parsed.elf.phdrs.find? (·.type == Layout.PhType.PT_DYNAMIC) = some p)
    (agree : st.parsed.elf.ptDynamicAgreement)
    (preRows : Array DynEntry) (path stop : DynEntry)
    (shape : Decode.decodeDynamic st.bytes sh.offset.val (sh.size.val/16) =
      (preRows.push path).push stop)
    (only : ∀ r ∈ preRows.toList, r.tag ≠ .null ∧ r.tag ≠ .rpath ∧ r.tag ≠ .runpath)
    (isPath : path.tag = .rpath ∨ path.tag = .runpath)
    (isStop : stop.tag = .null)
    (fit : sh.offset.val+preRows.size*16+16 ≤ st.bytes.size)
    (room : preRows.size < p.filesz.val/16)
    (eligible : ((st.parsed.elf.findIdxByName ".dynamic".toUTF8).bind
      (st.parsed.elf.sections[·]?)).any (·.type == Layout.ShType.SHT_NOBITS) = false)
    (ds : StringTable) (pool : st.parsed.elf.dynstr = some ds)
    (text : ByteArray) (lookup : ds.lookup path.value.toNat = some text)
    (absent : st.parsed.elf.findIdxByName ResolutionCache.sectionName.toUTF8 = none)
    (sep : TableSeparation h (p.offset.val+preRows.size*16) 16) :
    ∃ out, (flagRunActions removal opts).run st = (flagStep (.ok (.bytes out)) .path).run st ∧
      (st = initialState st.bytes st.parsed → NoPoolReaders st.parsed.elf →
        (flagRunActions removal opts).run st =
          (if out == st.bytes then pure ((),initialState st.bytes st.parsed) else do
            let target ← IO.ofExcept ((parse out).mapError (fun err => (CliError.parseFailed err).message))
            pure ((),⟨⟨out,target,#[],none⟩,none⟩))) ∧
      ReparsedTables st.bytes out h ∧
      (Parse.parseHeader out).map (fun oh =>
        ((Decode.decodePhdrs out oh.phoff.val oh.phnum.toNat).find? (·.type == Layout.PhType.PT_DYNAMIC)).map
          fun seg => Decode.decodeDynamic out seg.offset.val (seg.filesz.val/16)) =
        .ok (some (preRows.push ⟨.null,0⟩)) ∧
      (p.filesz.val/16 = sh.size.val/16 →
        (sourceFile out h).dynamic = some (preRows.push ⟨.null,0⟩)) := by
  obtain ⟨out,_,step,meaning,extent,frame⟩ := removal_to_step st opts h header bound i sh p
    selected decl kind ph agree preRows path stop shape only isPath isStop fit room eligible ds pool text lookup absent
  have tables := reparse_tables header ⟨extent,frame⟩ sep
  refine ⟨out,step,?_,tables,?_,?_⟩
  · intro initial separated
    exact step.trans ((congrArg (fun s => (flagStep (.ok (.bytes out)) .path).run s) initial).trans
      (flagStep_parse_only st.bytes out st.parsed separated))
  · have actual : (sourceFile out h).phdrs.find? (·.type == Layout.PhType.PT_DYNAMIC) = some p := by
      rw [tables.programs,← bound]
      exact ph
    rw [tables.header]
    change Except.ok (Option.map _ ((sourceFile out h).phdrs.find? _)) = _
    rw [actual]
    exact congrArg _ (congrArg some meaning)
  · intro cap
    have atSec : st.parsed.elf.sections[i]? = some (sectionFromShdr st.bytes sh) := by
      simp [bound,sectionsFromShdrs,Array.getElem?_map,decl]
    obtain ⟨hi,hs⟩ := Array.getElem?_eq_some_iff.mp atSec
    obtain ⟨j,hj,hp⟩ := Array.mem_iff_getElem.mp (Array.mem_of_find?_eq_some ph)
    have ptype : p.type = Layout.PhType.PT_DYNAMIC := by simpa using Array.find?_some ph
    unfold ElfFile.ptDynamicAgreement at agree
    rw [selected] at agree
    have same := agree hi j hj (hp ▸ ptype)
    rw [hp,hs] at same
    change p.offset = sh.offset at same
    rw [selected_content tables (bound ▸ selected) decl kind, ← same, ← cap,meaning]

#print axioms TableSeparation
#print axioms ReparsedTables
#print axioms reparse_tables
#print axioms ReparsedTables.dynamicIdx
#print axioms ReparsedTables.congruence
#print axioms selected_content
#print axioms removal_to_reparse

end Patchelf.Research.ProductionRemoval
