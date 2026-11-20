import ProjectedSpellingPool
import NameFrame
import SonameProjection

namespace Patchelf.Elf.ClassView.RuntimePathStop
open StoredNeeded NeededReplacement Patchelf.Research.Soname

/-- Keep disjoint and equal-byte overlaps cheap. For a changed table or pool,
    resolve the names in the source-elected cells with the proposed assignments. -/
def originalSpan (src : ByteArray) (ws : Words) (s : Span) :
    Except String {bytes // s.bytes (emit src ws) = bytes} := do
  if h : Licensed src ws [s] then
    return ⟨s.bytes src, emit_read h (by simp)⟩
  let ⟨valid⟩ ← demand (Licensed src ws []) "inconsistent planned writes"
  let ⟨fit⟩ ← demand (s.pos+s.len ≤ src.size) "name source outside file"
  return ⟨poolCells src ws s,poolCells_emitted valid fit⟩

private def nameValue (r : Except String (Option ByteArray)) : String ⊕ Option (Array UInt8) :=
  match r with
  | .ok a => .inr (a.map ByteArray.data)
  | .error e => .inl e

private theorem nameValue_injective (x y : Except String (Option ByteArray))
    (h : nameValue x = nameValue y) : x = y := by
  cases x with
  | error e => cases y <;> simp_all [nameValue]
  | ok a =>
    cases y with
    | error e => cases h
    | ok b =>
      cases a <;> cases b <;> simp_all [nameValue,ByteArray.ext_iff]

def sourceNames (f : Format) (src : ByteArray) (ws : Words) (table pool : Span) :
    Except String (PLift
      (StoredRunpath.names f (table.bytes (emit src ws)) (pool.bytes (emit src ws)) =
        StoredRunpath.names f (table.bytes src) (pool.bytes src))) := do
  if h : Licensed src ws [table,pool] then
    return ⟨by rw [emit_read h (s := table) (by simp),emit_read h (s := pool) (by simp)]⟩
  let ⟨t,ht⟩ ← originalSpan src ws table
  let ⟨p,hp⟩ ← originalSpan src ws pool
  let old := table.bytes src
  let count := old.size/f.symbol.size
  let ⟨size⟩ ← demand (t.size/f.symbol.size = count) "symbol count changed"
  let resolved := fun (t p : ByteArray) i => atName p (f.field t f.symbol (i*f.symbol.size) .name)
  let ⟨same⟩ ← demand (∀ i : Fin count, nameValue (resolved t p i) = nameValue (resolved old (pool.bytes src) i))
    "symbol name changed"
  return ⟨by
    rw [ht,hp]
    exact names_values f _ _ _ _ size (fun i hi => nameValue_injective _ _ (same ⟨i,hi⟩))⟩

end Patchelf.Elf.ClassView.RuntimePathStop
#print axioms Patchelf.Elf.ClassView.RuntimePathStop.sourceNames
