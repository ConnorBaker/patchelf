import AppendedRemovalContext
namespace ElfDenotation.AppendedRemoval
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SymbolObservation RuntimeSymbolBindings SymbolRunpathChoice
open NameOnly.RuntimeCore RuntimeTrailingRemoval SharedDynamicFormat SharedDocument UsefulConstruction DirectSpecification

private theorem payload_of_entries (input : readInput dst = .ok s) (observed : runtimeEntries dst = .ok es) :
    ∃ p, decode owners dst s.order s.programs = .ok p := by
  have raw := CommonRemoval.stages input
  unfold runtimeEntries at observed
  simp only [raw.1,raw.2.1,Bind.bind,Except.bind] at observed
  cases de : decode owners dst s.order s.programs with
  | ok p => exact ⟨p,rfl⟩
  | error msg =>
    change decode dynamicOwners dst s.order s.programs = .error msg at de
    simp [de] at observed

theorem stored_plan (c : Context src) (p : PoolSlot.Plan src text)
    (ok : clear c (storedWrites c.runtime) = true)
    (transport : ∃ base : Context src, ∃ idx, Nonempty (Transport base idx (PoolSlot.emit p.before .runpath p.code.index))) :
    Nonempty (CommonRemoval.Plan (PoolSlot.emit p.before .runpath p.code.index)) := by
  let b := p.before
  let dst := PoolSlot.emit b .runpath p.code.index
  have input := storedInputs p
  have eq := Except.ok.inj (c.inputRead.symm.trans input.1)
  have head := CommonRemoval.stages input.2
  have frame : Framed src dst (storedWrites c.runtime) := by
    refine ⟨by simp [dst,PoolSlot.emit,TrailingReactivation.fill,ScheduleMaterialization.eagerBuffer_eq],?_⟩
    intro i away
    apply DirectSlot.fillOutside
    simpa only [eq,slot,ofBoundary,StrippedRemoval.position] using away (slot c.runtime,16) (by simp [storedWrites])
  obtain ⟨actual,de⟩ := payload_of_entries input.2 (PoolSlot.emit_effect p .runpath).runtime
  have old := decode_sound owners (NeededSourceFacts.source_payload b)
  have referencesEq : references owners b.image.dynamic.rows =
      references owners (append (ofBoundary b) p.code.index).rows := by
    have none : (registry owners).lookup (RuntimeSlot.pathRow p.code.index).1.val=none := by rfl
    simp [append,ofBoundary,references,rowReferences_eq,none]
  have pool := pool_frame frame.1 old.2.1 referencesEq
  have raw := decode_sound owners de
  have rows := Except.ok.inj (raw.1.symm.trans head.2.2.2)
  rw [←rows] at pool
  have poolEq := Except.ok.inj (raw.2.1.symm.trans pool)
  let off := b.image.layout.program.offset.val+b.image.dynamic.rows.length*16
  have pos : StrippedRemoval.position b b.image.dynamic.rows.length = off := rfl
  have room := p.slots.room
  have outside (r : Nat×Nat) (mem : r ∈ DirectSlot.guardRanges b p.slots.got.got) (nz : r.2 ≠ 0) :
      Apart r.1 r.2 off 16 := (room.clear r mem).resolve_left nz
  have hclear := outside (0,64) (by simp [DirectSlot.guardRanges]) (by decide)
  have hdr : 64 ≤ off := by rcases hclear with h|h <;> dsimp at h <;> omega
  have count : b.image.header.phnum.val = b.image.programs.length := by
    simpa only [List.length_range] using (List.mapM_eq_ok_iff_forall₂.mp b.programsRead).length_eq
  have pnum : b.image.header.phnum.val ≠ 0 := by
    intro zero
    have nil : b.image.programs=[] := List.length_eq_zero_iff.mp (count.symm.trans zero)
    have which := b.image.layout.programSelected
    simp [nil] at which
  obtain ⟨_,_,inside,_,_⟩ := cstringAt_success _ _ _ _ _ (readText_observed p.code.denotes)
  have ph := outside (b.image.header.phoff.val,b.image.header.phnum.val*56) (by simp [DirectSlot.guardRanges]) (by dsimp; omega)
  have str := outside (b.image.dynamic.pool.offset,b.image.dynamic.pool.size)
    (by simp [DirectSlot.guardRanges,DirectBoundary.protectedRanges]) (by dsimp [b]; omega)
  obtain ⟨_,walked⟩ := source_dynamic_prefix b
  apply plan (i:=p.code.index) (oldPool:=b.image.dynamic.pool) c ok (by simp [storedWrites]) frame
  · simpa only [eq] using input.2
  · simpa only [eq,append,ofBoundary,dst,b] using de
  · exact poolEq
  · intro row mem
    have hp := room.pathless row (by simpa only [eq,ofBoundary] using mem)
    simpa [retained] using hp
  · simpa only [eq,ofBoundary,b] using dynamicPrefix_nonzero walked
  · have cap := room.pt; rw [eq]; change p.before.image.dynamic.rows.length < p.before.image.layout.program.fileSize.val/16
    omega
  · exact GapInsertion.source_header_fits b
  · simpa only [eq,slot,ofBoundary,StrippedRemoval.position] using PoolSlot.fits b
  · simpa only [eq,ofBoundary,slot,off,b] using hdr
  · simpa only [eq,ofBoundary,slot,off,b] using ph
  · simpa only [eq,ofBoundary,slot,off,b] using str
  · exact transport
end ElfDenotation.AppendedRemoval
