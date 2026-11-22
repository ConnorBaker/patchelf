import FamilyInput
open Patchelf Elf Adapter
namespace TypedPlaced

theorem dynamic_of_idx (e : ElfFile) {i : Nat} (found : e.dynamicIdx=some i) : ∃ ds, e.dynamic=some ds := by
  obtain ⟨hi,kind⟩ := e.findUniqueTypeIdx_section_type _ _ found
  unfold ElfFile.dynamic
  rw [found]
  simp only [ElfFile.contentAt,Option.bind_some,dif_pos hi]
  unfold Section.type at kind
  cases c : e.sections[i].content <;> simp only [c,SectionContent.type] at kind
  case dynamic entries => exact ⟨_,rfl⟩
  case raw ty proof bytes => subst ty; contradiction
  all_goals exfalso; revert kind; decide

def originalDynamic (v : ValidElfFile) (d : DynamicSection v.dynstr) (raw : ByteArray) :=
  let p := v.dynstr.toTable.appendPathBytes raw
  have size : p.size=v.dynstr.size+raw.size+1 := by simp [p,StringSection.size,StringTable.appendPathBytes,ByteArray.size_push]
  (d.rebase (ds':=p) (by change v.dynstr.size≤p.size;omega)).setRpathTag true ⟨v.dynstr.size,by omega⟩

private def transfer {ds dt : StringSection} (p : PatchState ds) : PatchState dt :=
  ⟨p.result,p.typedNeededIdx,p.flags1Applied,p.debugApplied,p.rpathApplied,p.runpathApplied,p.sonameApplied,p.nullEntry⟩

private theorem step (v : ValidElfFile) (d : DynamicSection v.dynstr) (raw : ByteArray) (st r) :
    patchStep (originalDynamic v d raw) (transfer st) r =
      transfer (patchStep (originalDynamic v d ByteArray.empty) st r) := by
  rcases r with ⟨tag,x⟩; cases tag <;> simp only [patchStep,originalDynamic,DynamicSection.setRpathTag,if_true,
    DynamicSection.rebase,transfer,Array.size_map,Array.getElem_map,Fin.val_castLE]
  all_goals first | rfl | (split <;> rfl) | (cases d.soname <;> rfl) | (cases d.flags1 <;> rfl) | (cases d.debug <;> rfl)
theorem patchReads (v : ValidElfFile) (d : DynamicSection v.dynstr) (raw : ByteArray) (rows : Array DynEntry) :
    patchDynamicEntries rows (originalDynamic v d raw) =
      patchDynamicEntries rows (originalDynamic v d ByteArray.empty) := by
  have fold := Array.foldl_hom transfer (xs:=rows) (init:=patchInit (v.dynstr.toTable.appendPathBytes ByteArray.empty)) (step v d raw)
  unfold patchDynamicEntries
  rw [show rows.foldl (patchStep (originalDynamic v d raw)) (patchInit _) = _ from fold]
  simp only [transfer,appendSurplusNeeded,originalDynamic,DynamicSection.rebase,DynamicSection.setRpathTag,
    if_true,Array.size_map,Array.getElem_map,Fin.val_castLE,Option.map_map]
  rfl
end TypedPlaced

