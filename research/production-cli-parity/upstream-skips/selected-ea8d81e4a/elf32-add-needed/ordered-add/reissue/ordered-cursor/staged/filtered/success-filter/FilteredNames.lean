import CursorRoles
import Names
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
  apply CacheRemoval.selectOk _ mask _ seen
  intro i pair member hx
  cases h : read i <;> simp [h,bind,Except.bind,pure,Except.pure] at hx
  subst pair
  exact per _ member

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
