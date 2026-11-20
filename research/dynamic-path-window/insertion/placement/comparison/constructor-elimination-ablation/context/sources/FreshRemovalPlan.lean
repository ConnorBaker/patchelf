import AppendedRemovalContext
namespace ElfDenotation.AppendedRemoval
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SymbolObservation RuntimeSymbolBindings SymbolRunpathChoice
open NameOnly.RuntimeCore RuntimeTrailingRemoval SharedDynamicFormat

theorem fresh_plan (c : Context src)
    (head : runtimeHeader src = .ok (o,h)) (ps : readPrograms src o h = .ok programs)
    (de : SharedDynamicFormat.decode owners src o programs = .ok payload)
    (sel : programs.filter (fun p => p.kind.val == 2) = [owner])
    (g : SingleSourceNewText.Resources src o h payload owner text last)
    (ok : clear c (freshWrites c.runtime payload.pool text) = true)
    (transport : ∃ base : Context src, ∃ idx, Nonempty (Transport base idx (SingleSourceNewText.realize head ps de sel g).target)) :
    Nonempty (CommonRemoval.Plan (SingleSourceNewText.realize head ps de sel g).target) := by
  let r := SingleSourceNewText.realize head ps de sel g
  have stages := freshInputs head ps de sel g
  have eq := Except.ok.inj (c.inputRead.symm.trans stages.1)
  have frame : Framed src r.target (freshWrites c.runtime payload.pool text) := by
    refine ⟨rfl,?_⟩
    intro i away
    apply (SingleSourceNewText.writes_frame head ps de sel g i _ _).2
    · exact away (SingleSourceNewText.textPosition payload.pool text,text.val.length+1) (by simp [freshWrites])
    · simpa [slot,eq] using away (slot c.runtime,16) (by simp [freshWrites,storedWrites])
  have target := r.after
  have raw := CommonRemoval.stages stages.2
  have hd : runtimeHeader r.target = .ok (o,h) := raw.1
  have hp : readPrograms r.target o h = .ok programs := raw.2.1
  simp only [RuntimeTrailingRemoval.runtime,hd,hp,Bind.bind,Except.bind] at target
  have fit := (row_wire g.next).1
  change owner.offset.val+(payload.rows.length+1)*16+16 ≤ src.size at fit
  apply plan (i:=⟨_,g.index⟩) (oldPool:=payload.pool) c ok (by simp [freshWrites,storedWrites]) frame
  · simpa only [eq] using stages.2
  · simpa only [eq,r] using target
  · rfl
  · simpa only [eq] using List.all_eq_true.mp g.pathless
  · simpa only [eq] using g.nonzero
  · simpa only [eq] using Nat.lt_of_succ_lt g.capacity
  · exact g.headerFit
  · simpa only [eq,slot] using (show owner.offset.val+payload.rows.length*16+16 ≤ src.size by omega)
  · simpa only [eq,slot] using g.slotHeader
  · simpa only [eq,slot] using g.slotPht
  · simpa only [eq,slot] using g.slotPool
  · exact transport
end ElfDenotation.AppendedRemoval
