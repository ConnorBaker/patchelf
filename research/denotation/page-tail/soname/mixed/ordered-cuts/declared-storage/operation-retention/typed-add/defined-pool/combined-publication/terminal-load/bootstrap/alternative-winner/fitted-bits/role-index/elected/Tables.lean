import Names
import MipsPrelude
import Patchelf.Elf.SourceInsertion.PlacedFields
import Patchelf.Elf.SourceInsertion.RowDecoder
open Patchelf Elf ClassView StoredNeeded
namespace IndexedNames

theorem field (src : ByteArray) (ws : Words) (f : Format) (s : Schema) (pos : Nat)
    (fit : pos+s.size ≤ src.size) :
    f.field (emit src ws) s pos = I386Image.sourceRow src ws f s pos := by
  funext k
  rw [← f.field_bytes _ _ _ (show pos+s.size ≤ (emit src ws).size by simpa using fit) k]
  simp only [I386Image.sourceRow,I386Image.sparse,dif_pos fit]
  rw [← ModeVersions.window_eq]

/-- Predict only reached scalar fields and the stopping tag, under this table's own original election. -/
def decoded (src : ByteArray) (ws : Words) (f : Format) (s : Span) (rs : Rows) :
    E (PLift (f.rows (emit src ws) s = .ok rs)) := do
  let ⟨inside,whole,room⟩ ← needP (s.within src.size = true ∧ s.len%f.dynamic.size=0 ∧ rs.size<s.len/f.dynamic.size)
    "no complete terminating record"
  let base := fun i => s.pos+i*f.dynamic.size
  let get := fun i => I386Image.sourceRow src ws f f.dynamic (base i)
  let ⟨active⟩ ← needP (∀ i : Fin rs.size, base i+f.dynamic.size ≤ src.size ∧ rs[i].1 ≠ 0 ∧
    get i .tag = rs[i].1 ∧ get i .value = rs[i].2) "another role's active record conflicts"
  let ⟨terminal,zero⟩ ← needP (base rs.size+f.dynamic.size ≤ src.size ∧ get rs.size .tag=0) "changed stopping tag"
  return ⟨CompactProof.decode_rows _ _ _ _ (by simpa using inside) whole room (fun i => by
    have h := active i
    rw [field src ws f _ _ h.1]
    exact h.2) (by rw [field src ws f _ _ terminal]; exact zero)⟩

theorem origin {v : View} (src : ByteArray) (ws : Words) (ls : List LoadPages) (a n : Nat) :
    v.runtimeOrigin (some ls) (emit src ws) a n = v.runtimeOrigin (some ls) src a n := by
  simp only [View.runtimeOrigin,emit_size]
  split <;> rfl

def coord (rs : Rows) (tag : Nat) := dynamicValue rs tag "runtime string-table coordinate" "missing tag"

structure Read (src : ByteArray) (ws : Words) (raw : ByteArray) (tag : Nat) (v : View) (ls : List LoadPages)
    (pht : Nat) where
  oldRows : Rows
  oldPool : Span
  fresh : v.mappedRefsWith (emit src ws) ls pht pathRoleStrings =
    .ok ((oldRows.toList.filterMap (want (oldPool.bytes src) raw tag)).toArray)
  extent : Span
  table : Span
  originalExtent : v.dynamicExtents src pht = #[extent]
  originalTable : v.runtimeOrigin (some ls) src extent.pos (extent.len/v.format.dynamic.size*v.format.dynamic.size) = .ok table
  freshTable : v.runtimeOrigin (some ls) (emit src ws) extent.pos (extent.len/v.format.dynamic.size*v.format.dynamic.size) = .ok table
  address : Nat
  size : Nat
  originalPool : v.runtimeOrigin (some ls) src address size = .ok oldPool
  freshPool : v.runtimeOrigin (some ls) (emit src ws) address size = .ok oldPool
  original : v.mappedStringTable src ls pht = .ok (oldRows,
    address,oldPool.bytes src)

def singleton (rs : Array Span) : E {d : Span // rs = #[d]} :=
  match h : rs.toList with
  | [d] => .ok ⟨d,Array.toList_inj.mp h⟩
  | _ => .error "expected exactly one runtime DYNAMIC"

def mapped (src : ByteArray) (ws : Words) (raw : ByteArray) (tag : Nat) (v : View)
    (ls : List LoadPages) (pht : Nat) (mode : tag = 15 ∨ tag = 29)
    (same : v.dynamicExtents (emit src ws) pht = v.dynamicExtents src pht) :
    E (Read src ws raw tag v ls pht) := do
  let extents := v.dynamicExtents src pht
  let ⟨extent,one⟩ ← singleton extents
  let len := extent.len / v.format.dynamic.size * v.format.dynamic.size
  let ⟨table,found⟩ ← marked (v.runtimeOrigin (some ls) src extent.pos len)
  let ⟨old,hs⟩ ← marked (v.format.rows src table)
  let rs := old.map (row tag)
  let ⟨rows⟩ ← decoded src ws v.format table rs
  let ⟨addr,ha⟩ ← marked (coord old 5)
  let ⟨size,hz⟩ ← marked (coord old 10)
  let ⟨addr2,sameA⟩ ← marked (coord rs 5)
  let ⟨size2,sameZ⟩ ← marked (coord rs 10)
  let ⟨ea,ez⟩ ← needP (addr2 = addr ∧ size2 = size) "changed STRTAB coordinates"
  let ⟨pool,back⟩ ← marked (v.runtimeOrigin (some ls) src addr size)
  let ⟨fit⟩ ← needP (pool.pos+pool.len ≤ src.size) "mapped bytes outside source"
  let ⟨names⟩ ← role src ws pool old raw tag fit mode
  have oldD : v.mappedDynamic src ls pht = .ok (extent.pos,old) := by
    unfold View.mappedDynamic
    rw [show v.dynamicExtents src pht = #[extent] from one]
    change (do let rs ← v.activeRuntimeRows src extent.pos extent.len (some ls); pure (extent.pos,rs)) = _
    change v.runtimeOrigin (some ls) src extent.pos (extent.len/v.format.dynamic.size*v.format.dynamic.size) = _ at found
    simp only [View.activeRuntimeRows,found,hs,pure,Except.pure,bind,Except.bind]
  have newD : v.mappedDynamic (emit src ws) ls pht = .ok (extent.pos,rs) := by
    unfold View.mappedDynamic
    rw [same,show v.dynamicExtents src pht = #[extent] from one]
    change (do let rs ← v.activeRuntimeRows (emit src ws) extent.pos extent.len (some ls); pure (extent.pos,rs)) = _
    change v.runtimeOrigin (some ls) src extent.pos (extent.len/v.format.dynamic.size*v.format.dynamic.size) = _ at found
    simp only [View.activeRuntimeRows,origin,found,rows,pure,Except.pure,bind,Except.bind]
  have oldP : v.mappedPool src ls old = .ok (addr,pool.bytes src) := by
    change dynamicValue old 5 _ _ = _ at ha
    change dynamicValue old 10 _ _ = _ at hz
    simp [View.mappedPool,ha,hz,View.runtimeBytes,back,pure,Except.pure,bind,Except.bind]
  have newP : v.mappedPool (emit src ws) ls rs = .ok (addr,pool.bytes (emit src ws)) := by
    unfold coord at sameA sameZ
    simp [View.mappedPool,sameA,sameZ,ea,ez,View.runtimeBytes,origin,back,pure,Except.pure,bind,Except.bind]
  return ⟨old,pool,by simpa only [View.mappedRefsWith,View.mappedStringTable,newD,newP,pure,
    Except.pure,bind,Except.bind] using names,extent,table,one,found,(origin src ws ls _ _).trans found,addr,size,back,(origin src ws ls _ _).trans back,by
    simp [View.mappedStringTable,oldD,oldP,pure,Except.pure,bind,Except.bind]⟩
end IndexedNames
