import CleanInput
import Position
open Patchelf Elf ClassView MappedPathSet PoolSource StoredNeeded
namespace Moved.Requested

abbrev Roles (α : Type) := Array α × List (Nat × List α)
def roles (f : PathNameRole → α) (s : PathNameSource) : Roles α :=
  (s.linked.map f,s.worlds.map fun (p,rs) => (p,rs.map f))
def across (g : α → β) (v : Roles α) : Roles β :=
  (v.1.map g,v.2.map fun (p,rs) => (p,rs.map g))
private theorem across_roles (f : PathNameRole → α) (g : α → β) (s : PathNameSource) :
    across g (roles f s) = roles (g ∘ f) s := by
  simp [across,roles,Array.map_map,List.map_map,Function.comp_def]

def namesAt (refs : PathStrings) (raw : ByteArray) :=
  let keep := (observePathRole refs).retained
  let cut := min (refs.findIdx (fun row => pathTag row.1)) keep.size
  (keep.extract 0 cut).push (15,some raw) ++ keep.extract cut keep.size

theorem observes (refs : PathStrings) (raw : ByteArray) :
    observePathRole (namesAt refs raw) = (observePathRole refs).setPath 15 (some raw) false := by
  apply (PathPosition.set_iff refs _ (by decide : pathTag 15) _).2
  unfold namesAt
  refine ⟨_,_,rfl,?_⟩
  rw [Array.extract_append_extract] <;> simp [Nat.max_eq_right (Nat.min_le_right ..)] <;> omega

private def outputs (r : PathRoleValue (Option ByteArray)) := r.retained ++ r.paths
theorem names (old now : PathNameSource) (raw : ByteArray) (nz : raw.isEmpty=false)
    (symbols : now.meaning.symbols = old.meaning.symbols)
    (sites : roles (·.strings) now = roles (fun r => namesAt r.strings raw) old) :
    normalize now.meaning = setMeaning old.meaning raw true := by
  have eq := congrArg (across (fun r : PathStrings => outputs (observePathRole r))) sites
  rw [across_roles,across_roles] at eq
  simp only [Function.comp_def,observes] at eq
  have l := congrArg Prod.fst eq
  have w := congrArg Prod.snd eq
  unfold normalize setMeaning requestMeaning mapStrings
  rw [nz]
  congr 1
  · simpa [roles,PathNameSource.meaning,Array.map_map,Function.comp_def,outputs] using l
  · simpa [roles,PathNameSource.meaning,List.map_map,Function.comp_def,outputs] using w

def unmasked (r : PathNameRole) := r.rows.filterMap fun (tag,value) =>
  if [5,10].contains tag || r.strings.any (fun x => x.1 == tag) then none else some (tag,value)
private def mask (kv : Nat × Nat) := (kv.1,if [3,4,6,7,12,13,17,23,25,26,32,34,36,
    0x6ffffef5,0x6ffffff0,0x6ffffffc,0x6ffffffe].contains kv.1 then 0 else kv.2)

private theorem scalar (s : PathNameSource) : policies s = across (·.map mask) (roles unmasked s) := by
  rw [across_roles]
  change roles (fun r => r.rows.filterMap (fun (k,v) =>
    if [5,10].contains k || r.strings.any (fun t => t.1 == k) then none else some (mask (k,v)))) s = _
  congr 1
  funext r
  simp only [Function.comp_apply,unmasked,Array.map_filterMap]
  apply Array.filterMap_congr rfl <;> try rfl
  funext ⟨k,v⟩
  dsimp only
  split <;> rfl

theorem policy (old now : PathNameSource) (rows : roles unmasked now = roles unmasked old) :
    policies now = policies old := by rw [scalar,scalar,rows]

theorem present (r : Moved.Result src raw) : hasRequestRole r.before raw=true := by
  have ok := r.moved
  cases h : r.before.linked[0]? with
  | none => simp [moveRawPool,h] at ok
  | some x =>
    have pos := (Array.getElem?_eq_some_iff.mp h).1
    simp [hasRequestRole,Array.isEmpty,show r.before.linked.size ≠ 0 by omega]
end Moved.Requested
