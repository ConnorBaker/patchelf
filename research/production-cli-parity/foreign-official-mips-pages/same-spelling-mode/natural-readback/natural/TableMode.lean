import Frame
import MipsRowScan
import TagLaw
namespace Patchelf.Elf.ClassView.ModeSource
open StoredNeeded

private theorem sameSpan {a b : Span} (pos : a.pos=b.pos) (len : a.len=b.len) : a=b := by
  cases a; cases b; congr

/-- Verify one scalar against an original read or the local assigned word.
Only the erased result mentions the emitted bytes. -/
def cell (f : Format) (src : ByteArray) (ws : Words) (reads : List Span)
    (license : Licensed src ws reads) (row : Nat) (slot : Slot) (wanted : Nat) :
    Option (PLift (f.field (emit src ws) f.dynamic row slot = wanted)) := do
  let s := f.dynamic.locate slot row
  if fits : s.pos+s.len ≤ src.size then
    if keep : Licensed src ws [s] ∧ f.read src s.pos s.len = wanted then
      have frame := emit_read keep.1 (List.mem_singleton_self s)
      return ⟨(s.read_congr frame fits emit_size f s.pos s.len (by omega) (by omega)).trans keep.2⟩
    ws.attach.findSome? fun ⟨(area,bytes),member⟩ =>
      if atPos : area.pos = s.pos then
        if width : area.len = s.len then
          if decode : f.read bytes 0 s.len = wanted then
            have equal : area=s := sameSpan atPos width
            have assigned : s.bytes (emit src ws) = bytes := equal ▸ emit_word license member
            have raw := s.read_bytes (emit src ws) (by simpa only [emit_size] using fits) f 0 s.len (by omega)
            some ⟨by change f.read (emit src ws) s.pos s.len = wanted; simpa only [Nat.add_zero,assigned,decode] using raw.symm⟩
          else none
        else none
      else none
  else none

/-- Match every requested active scalar and the original first NULL against the
    source assignment. The existing rows decoder supplies actual fresh readback. -/
def table (src : ByteArray) (ws : Words) (reads : List Span) (license : Licensed src ws reads)
    (f : Format) (area : Span) (want : Array (Nat × Nat)) :
    Option (PLift (f.rows (emit src ws) area = .ok want)) := do
  if fit : area.within src.size then
    if whole : area.len % f.dynamic.size = 0 then
      if room : want.size < area.len/f.dynamic.size then
        let pos := fun i => area.pos+i*f.dynamic.size
        let scalar := fun i => cell f src ws reads license (pos i)
        if active : ∀ i : Fin want.size, want[i].1 ≠ 0 ∧
            (scalar i .tag want[i].1).isSome ∧ (scalar i .value want[i].2).isSome then
          let stop ← scalar want.size .tag 0
          return ⟨CompactProof.decode_rows f _ area want (by simpa only [emit_size] using fit) whole room
            (fun i => ⟨(active i).1,((scalar i .tag want[i].1).get (active i).2.1).down,
              ((scalar i .value want[i].2).get (active i).2.2).down⟩) stop.down⟩
  none
/-- Reopen the original role at its own table and pool. Its path row may
    occur at another ordinal or address in another role. -/
def reopen (src : ByteArray) (ws : Words) (reads : List Span) (license : Licensed src ws reads)
    (f : Format) (r : DynamicStringRole) (tag : Nat) :
    Option (PLift (let wanted := r.rows.map fun (k,n) => if pathTag k then (tag,n) else (k,n)
      (f.rows (emit src ws) r.table = .ok wanted) ∧
      (f.rows (emit src ws) r.table >>= refStrings (r.pool.bytes (emit src ws))) =
        refStrings (r.pool.bytes src) wanted)) := do
  let wanted := r.rows.map fun (k,n) => if pathTag k then (tag,n) else (k,n)
  let rows ← table src ws reads license f r.table wanted
  if pool : Licensed src ws [r.pool] then
    have kept := emit_read pool (List.mem_singleton_self r.pool)
    return ⟨⟨rows.down,by rw [rows.down,kept]; rfl⟩⟩
  none

/-- The oldest and re-opened table/pool interpretations agree with the
    requested change of mode for complete original counted strings. -/
def retagText (tag : Nat) (text : ByteArray) (refs : Array (Nat × ByteArray)) :=
  refs.map fun (k,n) => if pathTag k then (tag,text) else (k,n)

private def originalResult (r : Except String α) : Option {z // r = .ok z} :=
  match r with
  | .ok z => some ⟨z,rfl⟩
  | .error _ => none

def textGoal (src : ByteArray) (ws : Words) (reads : List Span) (license : Licensed src ws reads)
    (f : Format) (r : DynamicStringRole) (tag : Nat) (text : ByteArray) :
    Option (PLift (f.rows (emit src ws) r.table = .ok (r.rows.map (tagOnly tag)) ∧ ∃ old : Array (Nat × ByteArray),
      refStrings (r.pool.bytes src) r.rows = .ok old ∧
      (f.rows (emit src ws) r.table >>= refStrings (r.pool.bytes (emit src ws))) =
        .ok (retagText tag text old))) := do
  let proof ← reopen src ws reads license f r tag
  let ⟨old,oldEq⟩ ← originalResult (refStrings (r.pool.bytes src) r.rows)
  if mode : tag = 15 ∨ tag = 29 then
    if same : ∀ x ∈ old, pathTag x.1 = true → x.2 = text then
      have action : old.map (tagOnly tag) = retagText tag text old := by
        apply Array.map_congr_left
        intro ⟨k,n⟩ member
        by_cases h : pathTag k = true
        · simpa [tagOnly,h] using same (k,n) member h
        · simp [tagOnly,h]
      return ⟨⟨proof.down.1,old,oldEq,by
        apply proof.down.2.trans
        change refStrings _ (r.rows.map (tagOnly tag)) = _
        rw [tag_refs _ _ mode,oldEq]
        exact congrArg Except.ok action⟩⟩
  none
end Patchelf.Elf.ClassView.ModeSource
