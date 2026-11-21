import Patchelf.CLI.PathOccurrences

open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.CLI
namespace OrderedPathSet

/-- The indices and incoming string references belong to the same original pool.
    The absent-path row position is supplied by the caller's representation. -/
def setRows (refs : PathStrings) (rows : Array (Nat × Nat)) (shared : Nat → Except String Bool)
    (raw : ByteArray) (force : Bool) (written := InterpSection.visible raw)
    (prependMissing := true) : Except String PathStrings := do
  let tag := if force then 15 else 29
  let (some i, other) := ShrinkPath.occurrences refs.zipIdx (·.1.1) Prod.snd (!force)
    | return if raw.isEmpty then refs else if prependMissing then #[(tag, some written)] ++ refs
      else refs.push (tag, some written)
  let some (_, some old) := refs[i]? | throw "invalid selected path occurrence"
  let converted := refs.set! i (tag, some written)
  if old == raw then return converted
  let some j := other | return converted
  let some (_, index) := rows[i]? | throw "missing selected path index"
  return if raw.size > old.size || (← shared (index + old.size)) then
    converted.set! j (15, some written) else converted

theorem roleGoal_eq (src : ByteArray) (v : View) (r : PathNameRole) (linked : Bool)
    (raw written : ByteArray) (force : Bool) :
    PathOccurrences.roleGoal src v r linked raw force written =
      setRows r.strings (r.rows.filter (fun row => pathStringTag row.1))
        (PathOccurrences.shared src v r linked) raw force written false := rfl

/-- On this two-pointer branch the only source sharing result consumed is
    the one for the selected name's terminator, including its possible error. -/
theorem one_read {refs : PathStrings} {rows : Array (Nat × Nat)} (h : ShrinkPath.occurrences refs.zipIdx (·.1.1) Prod.snd (!force) = (some i, some j))
    (r : refs[i]? = some (tag, some old)) (k : rows[i]? = some (kind, idx))
    (same : a (idx + old.size) = b (idx + old.size)) :
    setRows refs rows a raw force written pos = setRows refs rows b raw force written pos := by
  simp [setRows,h,r,k,same]

theorem missing_path_order (refs : PathStrings) (r : Nat × Option ByteArray)
    (absent : (refs.filter (fun p => pathTag p.1)).isEmpty = true) :
    ((#[r] ++ refs).filter (fun p => pathTag p.1)) =
      ((refs.push r).filter (fun p => pathTag p.1)) := by
  have empty : refs.filter (fun p => pathTag p.1) = #[] := by simpa [Array.isEmpty] using absent
  have push : refs.push r = refs ++ #[r] := by simp
  rw [push,Array.filter_append,Array.filter_append,empty]
  all_goals simp

/-- On an original readable pool, a reference into any suffix of the same
    C string (including its NUL) contributes once. Repeated offsets count. -/
def sharesEnd (pool : ByteArray) (refs : Array Nat) (stop : Nat) : Except String Bool := do
  unless pool[stop]? == some 0 do throw "invalid selected string end"
  let start := occurrenceStart pool stop
  return refs.countP (fun i => start ≤ i && i ≤ stop) > 1

end OrderedPathSet
#print axioms OrderedPathSet.roleGoal_eq
#print axioms OrderedPathSet.one_read
#print axioms OrderedPathSet.missing_path_order
