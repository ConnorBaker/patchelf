import Patchelf.Elf.ClassCacheInvalidation
namespace Patchelf.Elf.ClassView
open StoredNeeded

/-- The source-elected PT_NOTE kind cell is an original-role resource. The
    membership is checked against the original acquired assignments, not output. -/
structure CacheNoteSource (src : ByteArray) where
  plan : {p : CacheErasure // Licensed src p.words p.reads}
  acquired : cacheErasure src = .ok plan
  original : View
  original_read : view src = .ok original
  note : RuntimeCacheNote
  note_read : original.runtimeCacheNotes src = .ok [note]
  kind_assigned : original.format.program.locate .kind (original.phBase note.segment) ∈ plan.val.cells

def CacheNoteSource.kind (s : CacheNoteSource src) :=
  s.original.format.program.locate .kind (s.original.phBase s.note.segment)

private theorem program_kind_width (f : Format) (pos : Nat) :
    (f.program.locate .kind pos).len = 4 := by
  cases f with | mk wide msb => cases wide <;> rfl

private theorem read_zero4 (f : Format) :
    f.read ⟨Array.replicate 4 0⟩ 0 4 = 0 := by
  cases f with | mk wide msb => cases wide <;> cases msb <;> (simp [Format.read, Format.digit, Id.run]; rfl)

/-- Actual scalar interpretation used by noRuntimeCache's program-table query.
    The emitted cell is derived from original roles and the source licence. -/
theorem cache_note_kind_removed (s : CacheNoteSource src) :
    (scalar s.original.format s.kind).run (s.plan.val.output src) = .ok (0,[s.kind]) := by
  have bytes : s.kind.bytes (s.plan.val.output src) = ⟨Array.replicate s.kind.len 0⟩ :=
    emit_word s.plan.property (List.mem_map.mpr ⟨s.kind,s.kind_assigned,rfl⟩)
  have width : s.kind.len = 4 := program_kind_width _ _
  change Except.ok (s.original.format.read (s.kind.bytes (s.plan.val.output src)) 0 s.kind.len,[s.kind]) = _
  rw [bytes, width, read_zero4]

private local instance : LawfulBEq Span where
  eq_of_beq := by intro a b h; cases a; cases b; simpa [BEq.beq, instBEqSpan.beq] using h
  rfl := by intro a; cases a; simp [BEq.beq, instBEqSpan.beq]

/-- Executable original-only witness; the membership check relates independent
    source role election to the already acquired original write plan. -/
def acquireCacheNoteSource (src : ByteArray) : Except String (CacheNoteSource src) :=
  match acquired : cacheErasure src with
  | .error e => .error e
  | .ok plan =>
    match original_read : view src with
    | .error e => .error e
    | .ok original =>
      match note_read : original.runtimeCacheNotes src with
      | .ok [note] =>
        if kind_assigned : original.format.program.locate .kind
            (original.phBase note.segment) ∈ plan.val.cells then
          .ok ⟨plan,acquired,original,original_read,note,note_read,kind_assigned⟩
        else .error "source NOTE kind is not assigned by cache erasure"
      | _ => .error "source does not elect one cache record"

/-- This is exactly the kind discriminator preceding memory/payload acquisition
    in noteAreasIn. It does not assert fresh table/world re-election. -/
theorem cache_note_kind_skipped (s : CacheNoteSource src) :
    ((scalar s.original.format s.kind).run (s.plan.val.output src)).map
      (fun p => p.1 != 4) = .ok true := by
  rw [cache_note_kind_removed]
  rfl

/-- Actual local cache computation succeeds and its elected source NOTE scalar
    is interpreted as zero; no target checker outcome occurs in the premises. -/
theorem cache_note_source_useful (s : CacheNoteSource src) :
    ∃ out, (cacheErasure src).map (fun p => p.val.output src) = .ok out ∧
      (scalar s.original.format s.kind).run out = .ok (0,[s.kind]) := by
  refine ⟨s.plan.val.output src,?_,cache_note_kind_removed s⟩
  rw [s.acquired]
  rfl

#print axioms cache_note_source_useful

#print axioms cache_note_kind_skipped

#print axioms cache_note_kind_removed
end Patchelf.Elf.ClassView
