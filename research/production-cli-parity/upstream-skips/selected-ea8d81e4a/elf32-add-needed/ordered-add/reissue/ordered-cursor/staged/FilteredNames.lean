import CursorRoles
open Patchelf Elf ClassView OrderedAdd StoredNeeded I386Image
set_option linter.unusedSimpArgs false
namespace CompiledDependencies
def addressOf (rows : Array Row) := rows.foldl (fun base r => if r.1==5 then r.2 else base) 0
def offsetsOf (rows : Array Row) := rows.toList.filterMap (fun r => if r.1==1 then some r.2 else none)
def perIndex (src : ByteArray) (ls : List LoadPages) (base i : Nat) := do
  return (i,← mappedName src ls (base+i))
theorem spelling (src : ByteArray) (ls : List LoadPages) (rows : Array Row) :
    mappedNames src ls rows=(offsetsOf rows).mapM (perIndex src ls (addressOf rows)) := rfl

theorem selectReads (read : Nat → Except String ByteArray) (ids : List Nat) (all : List (Nat × ByteArray))
    (mask : Nat → Bool) (drop : ByteArray) (seen : (ids.mapM fun i => do return (i,←read i))=.ok all)
    (per : ∀ p ∈ all, mask p.1=(p.2 != drop)) :
    ((ids.filter mask).mapM fun i => do return (i,←read i))=.ok (all.filter (·.2 != drop)) := by
  induction ids generalizing all with
  | nil => cases seen; rfl
  | cons i rest ih =>
    rw [List.mapM_cons] at seen
    cases hn : read i with
    | error e => rw [hn] at seen; contradiction
    | ok name =>
      cases ht : (rest.mapM fun j => do return (j,←read j) : Except String (List (Nat × ByteArray))) with
      | error e => rw [hn,ht] at seen; contradiction
      | ok tail =>
        rw [hn,ht] at seen
        cases seen
        have single := per (i,name) (by simp)
        have later := ih tail ht (fun x h => per x (by simp [h]))
        change mask i=(name != drop) at single
        simp only [bind_pure_comp] at later
        cases b : mask i <;> simp [b,←single,later,hn]
        rfl

theorem mapped_filtered (src : ByteArray) (ls : List LoadPages) (old fresh : Array Row)
    (mask : Nat → Bool) (drop : ByteArray) (before : List (Nat × ByteArray))
    (base : addressOf fresh = addressOf old)
    (keys : offsetsOf fresh = (offsetsOf old).filter mask)
    (seen : mappedNames src ls old=.ok before)
    (per : ∀ p ∈ before, mask p.1=(p.2 != drop)) :
    mappedNames src ls fresh=.ok (before.filter (·.2 != drop)) := by
  rw [spelling] at seen ⊢
  rw [base,keys]
  exact selectReads _ _ _ _ _ seen per
end CompiledDependencies
#print axioms CompiledDependencies.mapped_filtered
