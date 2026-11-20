import MaskedContent
open Patchelf.Elf Patchelf.CLI Encoder
open Patchelf.Research.TablePlacement
namespace FixedOrigin.PlacedDynamic
set_option maxHeartbeats 200000

theorem dynamic_contents (a b : ElfFile) (size : a.sections.size = b.sections.size)
    (content : ∀ i (ha : i < a.sections.size) (hb : i < b.sections.size),
      (a.sections[i]'ha).content = (b.sections[i]'hb).content) : a.dynamic = b.dynamic := by
  have idx : a.dynamicIdx = b.dynamicIdx := by
    unfold ElfFile.dynamicIdx ElfFile.findUniqueTypeIdx
    apply ElfFile.firstIdxWhereIn_congr a.sections b.sections (fun s => s.type = Layout.ShType.SHT_DYNAMIC) size
    intro i ha hb
    simp only [Section.type,content i ha hb]
    rfl
  have acquired : a.contentAt a.dynamicIdx = b.contentAt b.dynamicIdx := by
    rw [idx]
    cases b.dynamicIdx with
    | none => rfl
    | some i =>
      simp only [ElfFile.contentAt,Option.bind_some]
      by_cases h : i < a.sections.size
      · rw [dif_pos h,dif_pos (by omega),content i h (by omega)]
      · rw [dif_neg h,dif_neg (by omega)]
  simp only [ElfFile.dynamic,acquired]

#print axioms dynamic_contents
theorem masked_dynamic (page : Option Nat) (e : ElfFile) (mask : Array Bool) (shared : Bool) :
    (growEOFWith page e (some mask) shared).dynamic = e.dynamic :=
  dynamic_contents (growEOFWith page e (some mask) shared) e (Relocations.Independent.masked_size page e mask shared)
    (Relocations.Independent.masked_content page e mask shared)

#print axioms masked_dynamic
theorem custom_dynamic (e : ElfFile) (f : DynEntry → DynEntry) :
    (syncDtAddrTagsInFile e f).dynamic = e.dynamic.map (·.map f) := by
  cases hDyn : e.dynamic with
  | none =>
    have hId : syncDtAddrTagsInFile e f = e := by
      unfold syncDtAddrTagsInFile
      cases e.dynamicIdx <;> rw [hDyn] <;> rfl
    rw [hId,hDyn]; rfl
  | some dyn =>
    obtain ⟨i,hIdx,hLt,hContent⟩ := ElfFile.dynamic_eq_some_elim e dyn hDyn
    have hSync : syncDtAddrTagsInFile e f = e.updateSectionContent i (.dynamic (dyn.map f)) := by
      unfold syncDtAddrTagsInFile
      rw [hIdx,hDyn]
      simp only [dif_pos hLt]
    rw [hSync]
    simp only [Option.map_some]
    unfold ElfFile.dynamic
    rw [ElfFile.updateSectionContent_dynamicIdx e i _ (by
      intro hi; simp [SectionContent.type,Section.type,hContent]),hIdx]
    unfold ElfFile.contentAt
    have bound : i < (e.updateSectionContent i (.dynamic (dyn.map f))).sections.size := by
      rw [ElfFile.updateSectionContent_sections_size]; exact hLt
    simp only [Option.bind_some,dif_pos bound]
    rw [ElfFile.updateSectionContent_getElem_self e i _ hLt bound]

#print axioms custom_dynamic
def backing (r : TableResources page e edited) : ElfFile :=
  let grown := r.bounds.grown page edited
  {grown with
    header := {grown.header with phoff := e.header.phoff}
    phdrs := (r.bounds.rows page edited).map (r.bounds.target page edited)}

theorem placed_rows (r : TableResources page e edited) (ds : StringTable) (rows : Array DynEntry)
    (pool : edited.dynstr = some ds) (dynamic : edited.dynamic = some rows) :
    r.placed.dynamic = some ((syncDtStrsz rows ds.bytes.size.toUInt64).map (placedAddress e (backing r))) := by
  change (RelocateSymbols.apply (syncDtStrszInFile edited) (syncDtAddrTagsInFile (backing r) (placedAddress e (backing r)))).dynamic = _
  rw [RelocateSymbols.dynamic,custom_dynamic]
  have original : (backing r).dynamic = (syncDtStrszInFile edited).dynamic :=
    masked_dynamic page (syncDtStrszInFile edited) (r.bounds.growth edited) true
  rw [original,syncDtStrszInFile_dynamic_synced edited ds rows pool dynamic]
  rfl
end FixedOrigin.PlacedDynamic
#print axioms FixedOrigin.PlacedDynamic.placed_rows
