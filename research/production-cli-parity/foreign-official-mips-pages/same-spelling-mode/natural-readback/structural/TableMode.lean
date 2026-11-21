import WindowRows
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

private def listed (xs : List Span) (s : Span) : Option (PLift (s ∈ xs)) :=
  xs.attach.findSome? fun ⟨q,h⟩ =>
    if x : q.pos=s.pos then
      if y : q.len=s.len then some ⟨sameSpan x y ▸ h⟩ else none
    else none

private def originalResult (r : Except String α) : Option {z // r = .ok z} :=
  match r with
  | .ok z => some ⟨z,rfl⟩
  | .error _ => none

/-- Reopen the original role at its own table and pool. Its path row may
    occur at another ordinal or address in another role. -/
def reopen (src : ByteArray) (ws : Words) (reads : List Span) (license : Licensed src ws reads)
    (f : Format) (r : DynamicStringRole) (tag : Nat) :
    Option (PLift (let wanted := r.rows.map fun (k,n) => if pathTag k then (tag,n) else (k,n)
      (f.rows (emit src ws) r.table = .ok wanted) ∧
      (f.rows (emit src ws) r.table >>= refStrings (r.pool.bytes (emit src ws))) =
        refStrings (r.pool.bytes src) wanted)) := do
  let ⟨original,source⟩ ← originalResult (f.rows src r.table)
  let pick ← (stringRow r.rows ⟨r.pool.bytes src⟩ none).toOption
  if rows : original = r.rows then
    if width : f.wide = false then
      if nz : tag ≠ 0 then
        if idx : pick < r.rows.size then
          if one : ∀ i : Fin r.rows.size, (pathTag r.rows[i].1=true ↔ i.val=pick) ∧ r.rows[i].1≠0 then
            if inside : r.table.within src.size then
              if whole : r.table.len%8=0 then
                if room : r.rows.size<r.table.len/8 then
                  if stop : f.field src f.dynamic (r.table.pos+r.rows.size*8) .tag=0 then
                    let left ← listed reads (leftOf r.table pick)
                    let right ← listed reads (rightOf r.table pick)
                    let chosen ← cell f src ws reads license (r.table.pos+pick*8) .tag tag
                    let fresh := rows_from_windows width src ws reads license r.table r.rows (rows ▸ source)
                      pick tag nz idx one inside whole room left.down right.down chosen.down stop
                    if pool : Licensed src ws [r.pool] then
                      have kept := emit_read pool (List.mem_singleton_self r.pool)
                      return ⟨⟨fresh,by rw [fresh,kept]; rfl⟩⟩
  none

/-- The oldest and re-opened table/pool interpretations agree with the
    requested change of mode for complete original counted strings. -/
def retagText (tag : Nat) (text : ByteArray) (refs : Array (Nat × ByteArray)) :=
  refs.map fun (k,n) => if pathTag k then (tag,text) else (k,n)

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
