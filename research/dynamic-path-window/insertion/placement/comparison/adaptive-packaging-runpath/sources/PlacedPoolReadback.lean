import PlacedPoolChoice
import RuntimeSymbolBindings
namespace ElfDenotation.PlacedPoolChoice
open Growth Growth.FormatSpec ScalarDescriptionProbe NameOnly.RuntimeCore LocalRoles SharedDynamicFormat
open RuntimeTrailingRemoval SingleSourcePlacedText RuntimeSymbolBindings DirectSpecification RoleCore

theorem Plan.frame (p : Plan source text extra) :
    p.result.target.size = source.size ∧ ∀ i,
    (∀ w ∈ writes p.payload p.owner text p.idx,i<w.1 ∨ w.1+w.2≤i) →
    p.result.target.byte i = source.byte i := by
  refine ⟨rfl,?_⟩
  intro i outside
  have row := outside (p.owner.offset.val+p.payload.rows.length*16,16) (by simp [writes])
  have txt := outside (p.payload.pool.offset+p.idx,text.val.length+1) (by simp [writes])
  exact (RuntimeSlot.frame i row).trans (RuntimePoolText.write_frame i (by
    simpa only [SingleSourcePlacedText.textPosition,Nat.add_assoc] using txt))

theorem Plan.inputs (p : Plan source text extra) :
    let s : Input := ⟨p.order,p.header,p.programs,p.owner,p.payload.rows⟩
    readInput source = .ok s ∧ readInput p.result.target =
      .ok (append s ⟨p.idx,p.resources.index⟩) := by
  let dst := p.result.target
  have fr := p.frame
  have targetHead := header_frame p.head (target:=dst) fr.1 p.resources.headerFit (fun i =>
    fr.2 i.val (by
      intro w hw
      simp only [writes,List.mem_cons,List.not_mem_nil,or_false] at hw
      rcases hw with rfl|rfl
      · left; have := p.resources.textHeader; change 64≤p.payload.pool.offset+p.idx at this; omega
      · left; have := p.resources.slotHeader; omega))
  have targetPrograms := table_frame p.head targetHead p.table (fun i hi j => by
    apply fr.2
    intro w hw
    simp only [writes,List.mem_cons,List.not_mem_nil,or_false] at hw
    have := j.isLt
    rcases hw with rfl|rfl
    · rcases p.resources.textPht with l|r <;> dsimp [SingleSourcePlacedText.textPosition] at * <;> omega
    · rcases p.resources.slotPht with l|r <;> omega)
  have decoded := p.result.after
  change runtime dst = _ at decoded
  simp only [RuntimeTrailingRemoval.runtime,targetHead,targetPrograms,Bind.bind,Except.bind] at decoded
  exact ⟨of_reads p.head p.table p.selected (decode_sound owners p.decoded).1,
    of_reads targetHead targetPrograms p.selected (decode_sound owners decoded).1⟩
theorem Plan.pathEffect (p : Plan source text extra) :
    RunpathChoice.Effect source p.result.target text := by
  have abs := RunpathChoice.absent_of_rows
    (entries_sound (SharedDynamicFormat.decode_sound owners p.decoded).2.2).1
    (fun r hr => by simpa [RuntimeTrailingRemoval.retained] using
      List.all_eq_true.mp p.resources.pathless r hr)
  apply RunpathChoice.observed (RunpathChoice.read_runtime p.result.before) abs
  simpa [List.map_append,entryMeaning,PathOrderProjection.pathEntry,RuntimeSlot.pathRow,
    RequestedEffects.PathMode.tag] using RunpathChoice.read_runtime p.result.after
end ElfDenotation.PlacedPoolChoice
