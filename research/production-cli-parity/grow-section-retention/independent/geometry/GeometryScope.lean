import Patchelf.Elf.Encoder
open Patchelf.Elf Patchelf.Elf.Layout
deriving instance DecidableEq for StringTable
deriving instance DecidableEq for DynEntry
namespace MapIndependent
private def header : ElfHeader :=
  ⟨⟨ByteArray.mk (Array.replicate 7 0), .systemV, ByteArray.mk (Array.replicate 8 0), rfl, rfl⟩,
   3,183,1,⟨0⟩,⟨64⟩,⟨256⟩,0,64,56,0,64,4,1⟩
private def raw : Section :=
  ⟨0,0,⟨0⟩,⟨0⟩,0,0,⟨1⟩,⟨0⟩,.raw ShType.SHT_NULL (by decide) ByteArray.empty⟩
private def names : StringTable := ⟨ByteArray.mk #[0,46,100,121,110,115,116,114,0]⟩
private def pool : StringTable := ⟨ByteArray.mk #[0,120,0]⟩
private def rows : Array DynEntry := #[⟨.needed,1⟩,⟨.strsz,3⟩,⟨.null,0⟩]
private def file : ElfFile := ⟨header,#[],#[raw,{raw with content := .strtab names},
  {raw with name := 1, content := .strtab pool},{raw with content := .dynamic rows}]⟩
private def setBadIndex (d : DynEntry) : DynEntry := {d with value := 999}
private def breakStop (d : DynEntry) : DynEntry := {d with tag := .needed}
private def changeSize (d : DynEntry) : DynEntry :=
  if d.tag = .strsz then {d with value := 999} else d
private def mapped (f : DynEntry → DynEntry) := file.updateSectionContent 3 (.dynamic (rows.map f))
theorem source_valid : file.IsValid := by decide +kernel
theorem source_pool : file.dynstr = some pool := by decide +kernel
theorem source_dynamic : file.dynamic = some rows := by decide +kernel
theorem source_index : file.dynamicIdx = some 3 := by decide +kernel
theorem bad_index_preserves_tags (d : DynEntry) : (setBadIndex d).tag = d.tag := rfl
theorem bad_index_invalid : ¬ (mapped setBadIndex).IsValid := by decide +kernel
theorem bad_stop_preserves_values (d : DynEntry) : (breakStop d).value = d.value := rfl
theorem bad_stop_invalid : ¬ (mapped breakStop).IsValid := by decide +kernel
theorem size_change_valid : (mapped changeSize).IsValid := by
  apply file.valid_mapDynamic source_valid pool rows 3 source_pool source_dynamic source_index (by decide)
  · intro d; unfold changeSize; split <;> rfl
  · intro d hd
    have ne : d.tag ≠ .strsz := by
      rw [DynEntry.isStringRef_iff] at hd
      rcases hd with h | h | h | h <;> simp [h]
    simp [changeSize,ne]
theorem changed_size_observed : ((rows.map changeSize)[1]'(by decide +kernel)).value = 999 := by decide +kernel
theorem arbitrary_map_geometry (f : DynEntry → DynEntry) : file.DynamicLayout (mapped f) := by
  apply ElfFile.DynamicLayout.of_cases
  exact Or.inr ⟨3, by decide +kernel, rows, f, rfl, rfl⟩
theorem geometry_does_not_imply_valid : file.DynamicLayout (mapped setBadIndex) ∧ ¬(mapped setBadIndex).IsValid :=
  ⟨arbitrary_map_geometry _, bad_index_invalid⟩
theorem geometry_does_not_imply_loadable : ¬ (mapped setBadIndex).IsLoadable := by
  intro h
  exact bad_index_invalid h.toIsValid
#print axioms arbitrary_map_geometry
#print axioms geometry_does_not_imply_valid
#print axioms geometry_does_not_imply_loadable
end MapIndependent
