import SingleSourceNewText
import RuntimePathMeaning
import PathOrderMeaning
namespace ElfDenotation.SingleSourceNewText
open Growth Growth.FormatSpec ScalarDescriptionProbe NameOnly.RuntimeCore LocalRoles SharedDynamicFormat
open RuntimeTrailingRemoval DirectSpecification RequestedEffects PathOrderProjection

theorem projected (head : runtimeHeader source = .ok (order,h))
    (ps : readPrograms source order h = .ok programs)
    (decoded : SharedDynamicFormat.decode owners source order programs = .ok payload)
    (selected : programs.filter (fun p=>p.kind.val==2)=[owner])
    (g : Resources source order h payload owner text last) :
    ∃ old target entries, meaning source = .ok old ∧ set source text = .ok target ∧
      meaning target = .ok entries ∧
      observe entries = observe (pathMeaning (some (.runpath,text)) old) := by
  obtain ⟨target,built,oldRead,newRead⟩ := useful head ps decoded selected g
  let old := payload.entries.map entryMeaning
  have absent : ∀ e∈old,PathOrderProjection.isPath e=false := by
    intro e member
    obtain ⟨entry,inside,rfl⟩ := List.mem_map.mp member
    have rows := (RoleCore.entries_sound (decode_sound owners decoded).2.2).1
    have hit : entry.row∈payload.rows := rows ▸ List.mem_map_of_mem inside
    have tags : entry.row.1.val≠15 ∧ entry.row.1.val≠29 := by
      simpa only [retained,Bool.and_eq_true,bne_iff_ne] using List.all_eq_true.mp g.pathless entry.row hit
    simp [PathOrderProjection.isPath,entryMeaning,tags.1,tags.2]
  refine ⟨old,target,old++[pathEntry .runpath text],?_,built,?_,?_⟩
  · simp [meaning,oldRead,old,Except.map]
  · simp [meaning,newRead,old,List.map_append,entryMeaning,pathEntry,RuntimeSlot.pathRow,PathMode.tag,Except.map]
  · simpa only [List.append_nil] using (restore_position .runpath text old [] (by simpa using absent)).symm
end ElfDenotation.SingleSourceNewText
