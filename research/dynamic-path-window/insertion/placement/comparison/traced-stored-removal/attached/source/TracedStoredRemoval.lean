import TracedStored
import TracedRemoval
namespace ElfDenotation.TracedPath
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SymbolObservation RuntimeSymbolBindings
open NameOnly.RuntimeCore RuntimeTrailingRemoval SharedDynamicFormat SharedDocument UsefulConstruction DirectSpecification
private theorem payload_of_entries (input : readInput dst = .ok s) (observed : runtimeEntries dst = .ok es) :
    ∃ p, decode owners dst s.order s.programs = .ok p := by
  have raw := stages input
  unfold runtimeEntries at observed
  simp only [raw.1,raw.2.1,Bind.bind,Except.bind] at observed
  cases de : decode owners dst s.order s.programs with
  | ok p => exact ⟨p,rfl⟩
  | error msg =>
    change decode dynamicOwners dst s.order s.programs = .error msg at de
    simp [de] at observed

theorem stored_plan (c : Context src) (p : PoolSlot.Plan src text)
    (safe : Safe c (slot c.runtime) 16) : Nonempty (Plan (PoolSlot.emit p.before .runpath p.code.index)) := by
  let b := p.before
  let dst := PoolSlot.emit b .runpath p.code.index
  have input := storedInputs p
  have eq := Except.ok.inj (c.inputRead.symm.trans input.1)
  have head := stages input.2
  have sz : dst.size=src.size := by simp [dst,PoolSlot.emit,TrailingReactivation.fill,ScheduleMaterialization.eagerBuffer_eq]
  obtain ⟨d,dr,_,_,_,ds⟩ := stored_transport c p safe
  obtain ⟨actual,de⟩ := payload_of_entries input.2 (PoolSlot.emit_effect p .runpath).runtime
  have old := decode_sound owners (NeededSourceFacts.source_payload b)
  have referencesEq : references owners b.image.dynamic.rows = references owners (append (ofBoundary b) p.code.index).rows := by
    have none : (registry owners).lookup (RuntimeSlot.pathRow p.code.index).1.val=none := by rfl
    simp [append,ofBoundary,references,rowReferences_eq,none]
  have pool := pool_frame sz old.2.1 referencesEq
  have raw := decode_sound owners de
  have rows := Except.ok.inj (raw.1.symm.trans head.2.2.2)
  rw [←rows] at pool
  have poolEq := Except.ok.inj (raw.2.1.symm.trans pool)
  let off := b.image.layout.program.offset.val+b.image.dynamic.rows.length*16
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
  have smaller {a n off : Nat} (h : Apart a n off 16) : Apart a n off 8 := by rcases h with h|h <;> unfold Apart <;> omega
  refine ⟨⟨d,actual,c.runtime.rows,RuntimeSlot.pathRow p.code.index,?_,?_,?_⟩⟩
  · simpa only [dr,eq,append,ofBoundary] using de
  · rw [dr]
    refine ⟨?_,Or.inr rfl,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · simpa only [eq,append,ofBoundary] using rows
    · intro row mem
      have hp := room.pathless row (by simpa only [eq,ofBoundary] using mem)
      simpa [retained] using hp
    · simpa only [eq,ofBoundary,b] using dynamicPrefix_nonzero walked
    · have cap := room.pt; rw [eq]; change p.before.image.dynamic.rows.length < p.before.image.layout.program.fileSize.val/16
      omega
    · change 64 ≤ dst.size
      rw [sz]
      exact GapInsertion.source_header_fits b
    · change _ ≤ dst.size
      rw [sz]
      simpa only [eq,append,ofBoundary,slot,StrippedRemoval.position,b] using PoolSlot.fits b
    · simpa only [eq,append,ofBoundary,slot,off,b] using hdr
    · simpa only [eq,append,ofBoundary,slot,off,b] using smaller ph
    · simpa only [eq,append,ofBoundary,slot,off,b,poolEq] using smaller str
  · intro i hi
    have away := safe i (ds ▸ hi)
    simpa only [dr,append,slot] using (show i < slot c.runtime ∨ slot c.runtime+8 ≤ i by omega)

structure Composed (src : Buffer) (text : Text) where
  set : Result src text
  removed : Removed set.target

def run (src : Buffer) (text : Text) : Except String (Composed src text) := do
  let set ← set src text
  return ⟨set,← remove set.target⟩

theorem run_useful (useful : Useful src text) : ∃ r, run src text=.ok r ∧ observe r.removed.target=observe src := by
  obtain ⟨c,⟨b,next,got,i,read,room,textRead⟩,safe⟩ := useful
  obtain ⟨p,prepared⟩ := PoolSlot.prepare_success read room i textRead
  let set := realize c p prepared safe
  have setEq : TracedPath.set src text=.ok set := by
    simp only [TracedPath.set,capture_source c,SharedLoadGeometry.attach_ok _ prepared,
      Bind.bind,Except.bind,safe,↓reduceDIte,Pure.pure,Except.pure]
    rfl
  obtain ⟨plan⟩ := stored_plan c p safe
  obtain ⟨removed,removeEq⟩ := remove_useful plan
  have delEq : remove set.target=.ok removed := removeEq
  refine ⟨⟨set,removed⟩,by simp only [run,setEq,delEq,Bind.bind,Except.bind,Pure.pure,Except.pure],?_⟩
  obtain ⟨retained,names,before,after⟩ := set.effect
  obtain ⟨observed,atSource,del⟩ := removed.effect
  have values := Except.ok.inj (after.symm.trans atSource)
  rw [←values] at del
  exact del.trans before.symm
end ElfDenotation.TracedPath
