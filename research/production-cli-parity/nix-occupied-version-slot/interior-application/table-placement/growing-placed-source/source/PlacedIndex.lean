import PlacedDynamic
open Patchelf.Elf Patchelf.CLI Encoder
open Patchelf.Research.TablePlacement
namespace FixedOrigin.PlacedDynamic

theorem masked_index (page : Option Nat) (e : ElfFile) (mask : Array Bool) (shared : Bool) :
    (growEOFWith page e (some mask) shared).dynamicIdx = e.dynamicIdx := by
  unfold ElfFile.dynamicIdx ElfFile.findUniqueTypeIdx
  apply ElfFile.firstIdxWhereIn_congr _ _ _ (Relocations.Independent.masked_size page e mask shared)
  intro i ha hb
  simp only [Section.type,Relocations.Independent.masked_content page e mask shared i ha hb]
  rfl

theorem placed_index (r : TableResources page e edited) : r.placed.dynamicIdx = edited.dynamicIdx := by
  change (RelocateSymbols.apply (syncDtStrszInFile edited)
    (syncDtAddrTagsInFile (backing r) (placedAddress e (backing r)))).dynamicIdx = _
  unfold ElfFile.dynamicIdx
  rw [RelocateSymbols.type_index]
  change (syncDtAddrTagsInFile (backing r) (placedAddress e (backing r))).dynamicIdx = _
  rw [(Relocations.Independent.custom_layout (backing r) (placedAddress e (backing r))).dynamic]
  change (growEOFWith page (syncDtStrszInFile edited) (some (r.bounds.growth edited)) true).dynamicIdx = _
  rw [masked_index,syncDtStrszInFile_dynamicIdx]
  rfl

theorem placed_content (r : TableResources page e edited) (ds : StringTable) (rows : Array DynEntry)
    (pool : edited.dynstr = some ds) (dynamic : edited.dynamic = some rows)
    (selected : edited.dynamicIdx = some i) :
    ∃ bound : i < r.placed.sections.size,
      (r.placed.sections[i]'bound).content =
        .dynamic ((syncDtStrsz rows ds.bytes.size.toUInt64).map (placedAddress e (backing r))) := by
  obtain ⟨j,idx,bound,content⟩ := ElfFile.dynamic_eq_some_elim _ _ (placed_rows r ds rows pool dynamic)
  rw [placed_index r,selected] at idx
  cases Option.some.inj idx
  exact ⟨bound,content⟩
end FixedOrigin.PlacedDynamic
#print axioms FixedOrigin.PlacedDynamic.placed_content
