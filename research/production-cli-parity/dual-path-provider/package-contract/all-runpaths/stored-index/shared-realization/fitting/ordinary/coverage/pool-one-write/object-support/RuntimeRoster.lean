import ObjectRead
open Patchelf Elf ClassView MappedPathSet PoolSource StoredNeeded I386Image

namespace SingleSource

abbrev bound (r : PathNameRole) := r.symbols.foldl (fun n a => max n a.size) 0
abbrev symCoord (r : PathNameRole) := dynamicValue r.rows 6 "ambiguous object symbols" "missing object symbols"

def Project.symbolRoster (q : Project src raw force) (r : PathNameRole) (ls : List LoadPages) :
    Except String (PLift (∀ (t : PathNameSource) (role : PathNameRole),
      t.view = (q.p.model src q.s.view.format).v → role.layers = ls →
      bound role = bound r → symCoord role = symCoord r →
      runtimeObjects (image q.p src) t role = runtimeObjects src q.s r)) := do
  let m := q.p.model src q.s.view.format
  if no : bound r = 0 then
    return ⟨by
      intro t role _ _ n _
      unfold bound at n no
      simp [runtimeObjects,n,no]⟩
  else
    let ⟨addr,read⟩ ← getRead (symCoord r)
    let n := (bound r)*q.s.view.format.symbol.size
    let ⟨before,old⟩ ← getRead (q.s.view.runtimeBytes (some r.layers) src addr n)
    let some off := pageOrigin ls ⟨addr,n⟩ | throw "non-affine runtime symbol rows"
    let area : Span := ⟨off,n⟩
    let ⟨origin⟩ ← mapped m q.frame ls area addr
    let ⟨physical⟩ ← q.held area
    let ⟨same⟩ ← demand (area.bytes src = before) "runtime symbol rows at projected origin differ"
    have table : m.v.runtimeBytes (some ls) m.out addr n = .ok before := by
      unfold View.runtimeBytes
      rw [show m.v.runtimeOrigin (some ls) m.out addr n = .ok area from origin]
      change .ok (area.bytes m.out) = (Except.ok (ε:=String) before)
      rw [show m.out=image q.p src from model_out,physical,same]
    return ⟨by
      intro t role view layers counts coords
      have yes : (bound r == 0) = false := by simpa using no
      rw [show m.out=image q.p src from model_out] at table
      unfold bound at counts yes
      unfold symCoord at coords read
      unfold runtimeObjects
      simp only [counts,yes,Bool.false_eq_true,↓reduceIte,coords,read,bind,Except.bind,view,layers]
      dsimp only [m,n,bound] at table old
      simp only [show (q.p.model src q.s.view.format).v.format = q.s.view.format from rfl,table,old]
      ⟩

end SingleSource
