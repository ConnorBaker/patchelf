import MappedBody
import RolePlan
open Patchelf Elf ClassView StoredNeeded
namespace StoredMeaning
private theorem loop_congr {xs : List α} {f g : α → β → Except String (ForInStep β)}
    (at_ : ∀ a ∈ xs, ∀ b, f a b=g a b) (init : β) : forIn xs init f=forIn xs init g := by
  induction xs generalizing init with
  | nil => rfl
  | cons a as ih =>
    simp only [List.forIn_cons]
    rw [at_ a (by simp) init]
    congr 1
    funext s
    cases s with
    | done _ => rfl
    | yield _ => exact ih (fun a h b => at_ a (by simp [h]) b) _

def lengths (v : View) (f : Format) (a : Nat) (c : RuntimeNameCounts64) :=
  ((v.sections.filter (fun s => s.kind==11 && s.addr==a)).map (·.file.len)).toList ++
  ((bounds c).filterMap id).map (·*f.symbol.size)

theorem groups_congr {old fresh : Nat → E NameGroup}
    (h : ∀ n ∈ lengths v f a c, fresh n=old n) :
    groupLoop v f a c fresh=groupLoop v f a c old := by
  unfold groupLoop
  simp only [←Array.forIn_toList,bind_pure_comp]
  congr 1
  · apply loop_congr
    intro s hs b
    rw [h s.file.len (by simp [lengths];left;exact ⟨s,by simpa using hs,rfl⟩)]
  · funext zs
    congr 1
    apply loop_congr
    intro i hi acc
    cases i with
    | none => rfl
    | some n =>
      dsimp only
      rw [h (n*f.symbol.size) (by simp [lengths];right;exact ⟨n,by simpa using hi,rfl⟩)]

private theorem empty_names (f : Format) (pool : ByteArray) :
    StoredRunpath.names f ByteArray.empty pool=.ok #[] := by
  simp [StoredRunpath.names,show Array.range 0=#[] by decide];rfl

/-- Give a source resource for each actual symbol-count read, including both zero-count roles. -/
def groupEqual (v : View) (src : ByteArray) (ws : Words) (ls : List LoadPages) (a n : Nat) (pool : Span) :
    E (PLift (groupRead v v.format (emit src ws) ls a (pool.bytes (emit src ws)) n =
              groupRead v v.format src ls a (pool.bytes src) n)) := do
  match e : v.runtimeOrigin (some ls) src a n with
  | .ok tab =>
    let ⟨old,h⟩ ← marked (StoredRunpath.names v.format (tab.bytes src) (pool.bytes src))
    let ⟨t⟩ ← StoredSections.demand (tab.pos+tab.len≤src.size) "table out of bounds"
    let ⟨p⟩ ← StoredSections.demand (pool.pos+pool.len≤src.size) "pool out of bounds"
    let ⟨r⟩ ← StoredSections.demand (Licensed src ws (symReads src v.format tab pool)) "changed symbol name/index"
    return ⟨by
      simp only [groupRead,View.runtimeBytes,origin_same,e,pure_bind]
      exact (group_emit h t p r).trans h.symm⟩
  | .error err =>
    let ⟨z⟩ ← StoredSections.demand (n=0) "non-contiguous original symbol backing"
    let ⟨fit⟩ ← StoredSections.demand (a≤256^v.format.word) "empty group address out of range"
    return ⟨by
      subst n
      have before := zero_group_bytes (ws:=[]) v ls e fit
      have old : v.runtimeBytes (some ls) src a 0=.ok ByteArray.empty := by simpa using before
      simp only [groupRead,zero_group_bytes v ls e fit,old,bind,Except.bind,empty_names]⟩

def allReads {α : Type} {p : α → Prop} (xs : List α) (check : (a : α) → E (PLift (p a))) :
    E (PLift (∀ a ∈ xs, p a)) := do
  match xs with
  | [] => return ⟨by simp⟩
  | x::xs =>
    let ⟨head⟩ ← check x
    let ⟨tail⟩ ← allReads xs check
    return ⟨by intro a h;rcases List.mem_cons.mp h with rfl|h;exact head;exact tail a h⟩
end StoredMeaning
