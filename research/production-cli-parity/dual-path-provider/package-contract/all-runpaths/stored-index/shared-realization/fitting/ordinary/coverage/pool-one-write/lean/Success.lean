import Readable
import Referents
open Patchelf Elf ClassView MappedPathSet PoolSource I386Image
namespace SingleSource

def value (q : Project src raw force) (r : Nat × Nat) :=
  if pathTag r.1 then some (InterpSection.visible raw) else (StringTable.mk q.p.base.pool).lookup r.2

def names (q : Project src raw force) (old : PathNameRole) :=
  (rows q old).filterMap fun r => if pathStringTag r.1 then some (r.1,value q r) else none

def resolved (q : Project src raw force) (old : PathNameRole) :
    Except String (PLift (pathRoleStrings (copied q.p raw) (rows q old)=.ok (names q old))) := do
  let rs := rows q old
  let origin := StringTable.mk q.p.base.pool
  let ⟨ready⟩ ← demand (∀ r ∈ rs, pathStringTag r.1 = true →
    if pathTag r.1 then r.2=q.p.base.pool.size else (origin.lookup r.2).isSome=true) "original name or appended path index"
  have lookup (r) (mem : r ∈ rs) (ht : pathStringTag r.1=true) :
      (StringTable.mk (copied q.p raw)).lookup r.2 = value q r := by
    have h := ready r mem ht
    cases hp : pathTag r.1
    · simp only [hp,Bool.false_eq_true,if_false] at h
      obtain ⟨n,seen⟩ := Option.isSome_iff_exists.mp h
      simpa [value,hp,←seen] using Research.ProductionInsertion.retained_pool_read q.p.base.pool (raw.push 0) r.2 n seen
    · simp only [hp,if_true] at h
      rw [value,hp,if_pos rfl,h]
      exact StringTable.lookup_of_stored_bytes _ _ _ (PoolAppend.countedTail _ _)
  have all : Resolve.Readable (copied q.p raw) rs := by
    intro r mem ht hp
    rw [lookup r mem ht,value,hp,if_neg (by decide)]
    simpa [hp] using ready r mem ht
  return ⟨by
    rw [Resolve.refs _ _ all]
    suffices same : rs.map (Resolve.refAt (copied q.p raw)) =
        rs.map (fun r => if pathStringTag r.1 then some (r.1,value q r) else none) by
      exact congrArg Except.ok (by simpa only [Array.filterMap_map,Function.id_comp,names,rs] using congrArg (Array.filterMap id) same)
    apply Array.map_congr_left
    intro r mem
    cases ht : pathStringTag r.1 <;> simp [Resolve.refAt,ht,lookup r mem]
  ⟩
end SingleSource
