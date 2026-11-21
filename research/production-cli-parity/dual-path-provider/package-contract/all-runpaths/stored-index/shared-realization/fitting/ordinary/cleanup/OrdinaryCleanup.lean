import Joined
import CleanupSource

open Patchelf Patchelf.Elf Patchelf.CLI ClassView MappedPathSet
namespace PackageRpath.Fitting

/-- The registered cleanup enumeration caps the capacity of every linked pool. -/
theorem beyondCleanupPool {before : PathNameSource} {r : PathNameRole} (member : r ∈ before.linked) (large : 512 < r.pool.size) :
    bounded before = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  have all := (Bool.and_eq_true_iff.mp yes).1
  have small := (Array.all_eq_true'.mp all) r member
  have size : r.pool.size ≤ 512 := of_decide_eq_true (Bool.and_eq_true_iff.mp small).1
  omega

/-- This is the exact no-recovery call in storedMode?. Once the original excludes
    cleanup, the remaining computation is the public role checker on the candidate. -/
theorem finishOnOriginal (src out w : ByteArray) (before : PathNameSource) (force : Bool)
    (skip : supported before = false ∨ bounded before = false) :
    finish src before w force out = check src before w force out := by
  rw [finish,Patchelf.Research.Fitting.ordinary_cleanup src out before skip]
  cases h : check src before w force out <;> simp only [h] <;> rfl

/-- Combine the source construction with the original cleanup profile. The receipt
    from bound contains the ordinary writer equation and both re-elected effects. -/
def beforeCheck (opts : Options) (src w : ByteArray) (keep : List Span := []) :
    Except String { p : PathNameSource × ParsedElf × {b // Stored.Effect src w b keep} //
      pathNameSource src = .ok (some p.1) ∧ parse src = .ok p.2.1 ∧
      replaceMultiplePathsBytes opts src p.2.1.elf w = .ok (.bytes p.2.2.val) ∧
      guarded src w keep = .ok p.2.2 ∧
      finish src p.1 w opts.forceRpath p.2.2.val = check src p.1 w opts.forceRpath p.2.2.val } := do
  let ⟨roles,seen⟩ ← StoredNeeded.marked (pathNameSource src)
  match roles with
  | none => throw "no original path roles"
  | some before => do
    if skip : supported before = false ∨ bounded before = false then
      let pick ← bound opts src w keep
      return ⟨(before,pick.val),seen,pick.property.1,pick.property.2.1,pick.property.2.2,
        finishOnOriginal src pick.val.2.val w before opts.forceRpath skip⟩
    throw "original roles permit cleanup"

theorem beforeCheck_of (read : pathNameSource src = .ok (some before))
    (skip : supported before = false ∨ bounded before = false)
    (original : bound opts src w keep = .ok pick) :
    ∃ result, beforeCheck opts src w keep = .ok result ∧ result.val = (before,pick.val) := by
  have marked {α} {x : Except String α} {a : α} (h : x = .ok a) :
      StoredNeeded.marked x = .ok ⟨a,h⟩ := by cases h; rfl
  unfold beforeCheck
  rw [marked read]
  simp [skip,original,Bind.bind,Except.bind,Pure.pure,Except.pure]

#print axioms beforeCheck_of
#print axioms beyondCleanupPool
#print axioms finishOnOriginal
#print axioms beforeCheck
end PackageRpath.Fitting
