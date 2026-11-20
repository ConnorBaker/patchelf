import RuntimeSymbolBindings
namespace ElfDenotation.RuntimeSymbolBindings
open Growth Growth.FormatSpec ScalarDescriptionProbe NameOnly.RuntimeCore LocalRoles SharedDynamicFormat
open UsefulConstruction StrippedRemoval TrailingReactivation DirectSlot RuntimeTrailingRemoval

def ofBoundary (b : DirectBoundary.Boundary src) : Input :=
  ⟨b.image.order,b.image.header,b.image.programs,b.image.layout.program,b.image.dynamic.rows⟩

theorem storedInputs (p : PoolSlot.Plan src text) :
    readInput src = .ok (ofBoundary p.before) ∧
    readInput (PoolSlot.emit p.before .runpath p.code.index) = .ok (append (ofBoundary p.before) p.code.index) := by
  let b := p.before
  let dst := PoolSlot.emit b .runpath p.code.index
  have sz : dst.size=src.size := by simp [dst,PoolSlot.emit,fill,ScheduleMaterialization.eagerBuffer_eq]
  have bytes (r : Nat×Nat) (mem : r ∈ guardRanges b p.slots.got.got)
      (i : Nat) (lo : r.1≤i) (hi : i<r.1+r.2) : dst.byte i = src.byte i := by
    apply fillOutside (PoolSlot.fits b)
    dsimp [b]
    rcases p.slots.room.clear r mem with z|l|r <;> omega
  have old := source_row_stages b
  have targetHead := header_frame old.1 sz (GapInsertion.source_header_fits b)
    (fun j => bytes (0,64) (by simp [guardRanges]) j.val (Nat.zero_le _) (by simp))
  have targetPrograms := table_frame old.1 targetHead b.programsRead (fun i hi j => by
    apply bytes (b.image.header.phoff.val,b.image.header.phnum.val*56) (by simp [guardRanges])
    · dsimp; omega
    · have := j.isLt; dsimp; omega)
  have cap := p.slots.room.pt
  have targetRows := dynamic_frame sz b.image.layout.programSelected old.2.1
    (appendedAt b .runpath (0,p.code.index,()) p.slots.next p.slots.room.following p.slots.room.zero _
      (by dsimp [b]; omega) (PoolSlot.fits b))
  exact ⟨of_reads old.1 b.programsRead b.image.layout.programSelected old.2.1,
    of_reads targetHead targetPrograms b.image.layout.programSelected targetRows⟩

open SingleSourceNewText in
theorem freshInputs (head : runtimeHeader source = .ok (o,h))
    (ps : readPrograms source o h = .ok programs)
    (de : SharedDynamicFormat.decode owners source o programs = .ok payload)
    (sel : programs.filter (fun p => p.kind.val == 2) = [owner])
    (g : Resources source o h payload owner text last) :
    let s : Input := ⟨o,h,programs,owner,payload.rows⟩
    readInput source = .ok s ∧
    readInput (realize head ps de sel g).target =
      .ok (append s ⟨poolIndex payload.pool text,g.index⟩) := by
  let run := realize head ps de sel g
  have fr := writes_frame head ps de sel g
  have targetHead := header_frame head (target:=run.target) (by rfl) g.headerFit (fun i =>
    (fr i.val (Or.inl (by have := g.textHeader; omega))
      (Or.inl (by have := g.slotHeader; omega))).2)
  have targetPrograms := table_frame head targetHead ps (fun i hi j => by
    apply (fr _ _ _).2
    · have := j.isLt; rcases g.textPht with l|r <;> omega
    · have := j.isLt; rcases g.slotPht with l|r <;> omega)
  have decoded := run.after
  simp only [RuntimeTrailingRemoval.runtime,targetHead,targetPrograms,Bind.bind,Except.bind] at decoded
  exact ⟨of_reads head ps sel (decode_sound owners de).1,
    of_reads targetHead targetPrograms sel (decode_sound owners decoded).1⟩

end ElfDenotation.RuntimeSymbolBindings
