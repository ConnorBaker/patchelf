import PlacedQueryDemand
import RehomeRemovalGeometry

namespace ElfDenotation.RelocationNames
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedDocument DirectSpecification
open TypedGapInsertion GapInsertion UsefulConstruction NameOnly.RuntimeCore

theorem emitted_profile (c : PlacementConditions true src before .runpath text rx rw relro dyn ri wi li di sym got ss ps)
    (de : SharedDynamicFormat.decode dynamicOwners dst o programs = .ok payload)
    (ordered : payload.entries.map entryMeaning = pathMeaning (some (.runpath,text)) (entriesMeaning before.image))
    (source : supported before.image.dynamic.rows = true) : supported payload.rows = true := by
  have newRows := (entries_sound (SharedDynamicFormat.decode_sound _ de).2.2).1
  have oldRows := NeededSourceFacts.entry_rows before
  have absent : ∀ e ∈ entriesMeaning before.image, PathOrderProjection.isPath e = false := by
    intro e mem
    obtain ⟨x,member,rfl⟩ := List.mem_map.mp mem
    have raw : x.row ∈ before.image.dynamic.rows := oldRows ▸ List.mem_map_of_mem member
    have no := List.all_eq_true.mp c.absent x.row raw
    simpa [PathOrderProjection.isPath,entryMeaning,Bool.or_eq_false_iff,Bool.and_eq_true,beq_eq_false_iff_ne,bne_iff_ne] using no
  have newTags := congrArg (List.map EntryMeaning.tag) (ordered.trans
    (PathOrderProjection.prepend_on_pathless _ _ _ absent))
  have tags : payload.rows.map (fun r => r.1.val) = 29 :: before.image.dynamic.rows.map (fun r => r.1.val) := by
    rw [newRows,←oldRows]
    simpa only [entriesMeaning,List.map_cons,List.map_map,Function.comp_def,entryMeaning,PathOrderProjection.pathEntry,RequestedEffects.PathMode.tag] using newTags
  let okTag := fun n : Nat => !([17,18,19,35,36,37,0x6000000f,0x60000010,0x60000011,
    0x60000012,0x6fffe000,0x6fffe001,0x6fffe003].contains n)
  change before.image.dynamic.rows.all (fun r => okTag r.1.val) = true at source
  change payload.rows.all (fun r => okTag r.1.val) = true
  have eq := congrArg (List.all · okTag) tags
  simp only [List.all_map,List.all_cons,show okTag 29=true from rfl,Bool.true_and,Function.comp_def] at eq
  exact eq.trans source
end ElfDenotation.RelocationNames
