import ScalarRole
import Patchelf.Elf.PathRoleRequest
open Patchelf Elf ClassView StoredNeeded MappedPathSet StoredMeaning
namespace StoredSections
abbrev demand (p : Prop) [Decidable p] (why : String) : Except String (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error why
abbrev requested (raw : ByteArray) (xs : PathStrings) := (observePathRole xs).setPath 29 (some raw) raw.isEmpty
def values (old : Array (Nat × Nat)) (i : Nat) := old.map fun (tag,k) => if tag=29 then (29,i) else (tag,k)

structure RowPair (src : ByteArray) (ws : Words) (f : Format) (area pool : Span)
    (old : Array (Nat × Nat)) (raw : ByteArray) (index : Nat) where
  before : PathStrings
  after : PathStrings
  numeric : Numeric src ws f area (values old index)
  original : pathRoleStrings (pool.bytes src) old = .ok before
  fresh : pathRoleStrings (pool.bytes (emit src ws)) (values old index) = .ok after
  requested : observePathRole after=requested raw before

def rowPair (src : ByteArray) (ws : Words) (f : Format) (area pool : Span)
    (old : Array (Nat × Nat)) (raw : ByteArray) (index : Nat) : Except String (RowPair src ws f area pool old raw index) := do
  let rs := values old index
  let ⟨fit⟩ ← demand (pool.pos+pool.len ≤ src.size) "original pool extends beyond the input"
  let ⟨num⟩ ← demand (Numeric src ws f area rs) "numeric DYNAMIC row or terminator differs"
  let ⟨live⟩ ← demand (∀ x ∈ rs.toList, pathStringTag x.1=true →
    ((StringTable.mk (pool.bytes src)).lookup x.2).isSome=true) "original referent missing"
  let ⟨rights⟩ ← demand (Licensed src ws (rowReads src pool rs)) "a selected C string changes"
  let ⟨before,hb⟩ ← marked (pathRoleStrings (pool.bytes src) old)
  let ⟨after,ha⟩ ← marked (pathRoleStrings (pool.bytes src) rs)
  let ⟨want⟩ ← demand (observePathRole after=requested raw before) "wrong original selected index"
  return ⟨before,after,num,hb,(rows_emit fit live rights).trans ha,want⟩
end StoredSections
#print axioms StoredSections.rowPair
