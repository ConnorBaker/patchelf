import Patchelf.Elf.PathDynamicAdvance
import Init.Data.Iterators.Lemmas.Consumers.Loop
open Std
namespace Patchelf.Elf.ClassView
open StoredNeeded

/-- The fixed family's original source obligations at one candidate. -/
def AdvanceFamily.Feasible (a : AdvanceFamily) (k : Nat) : Prop :=
  ∃ words reads, a.demands k = some (words,reads) ∧ Licensed a.src words reads

theorem AdvanceFamily.plan_iff (a : AdvanceFamily) (k : Nat) :
    (a.plan k).isSome ↔ a.Feasible k := by
  unfold plan Feasible
  cases h : a.demands k with
  | none => simp
  | some d =>
    rcases d with ⟨ws,ss⟩
    by_cases l : Licensed a.src ws ss <;> simp [l,guard,pure,Alternative.failure] <;> grind

theorem AdvanceFamily.find_feasible (a : AdvanceFamily) :
    (((1 : Nat)...=a.lastStart).iter.findSome? a.plan).isSome ↔
      ∃ k, 1 ≤ k ∧ k ≤ a.lastStart ∧ a.Feasible k := by
  rw [← Iter.findSome?_toList, List.findSome?_isSome_iff]
  change (∃ k, k ∈ ((1 : Nat)...=a.lastStart).toList ∧ _) ↔ _
  simp [Rcc.mem_toList_iff_mem,Rcc.mem_iff,and_assoc,plan_iff]

theorem AdvanceFamily.actual_hits (a : AdvanceFamily) :
    (((1 : Nat)...=a.lastStart).iter.findSome? a.atStart).isSome ↔
      ∃ k, 1 ≤ k ∧ k ≤ a.lastStart ∧ (a.atStart k).isSome := by
  rw [← Iter.findSome?_toList, List.findSome?_isSome_iff]
  change (∃ k, k ∈ ((1 : Nat)...=a.lastStart).toList ∧ _) ↔ _
  simp [Rcc.mem_toList_iff_mem,Rcc.mem_iff,and_assoc]
end Patchelf.Elf.ClassView
namespace Patchelf.Elf.ClassView
open StoredNeeded

theorem AdvanceFamily.has_room {bytes stride kept k : Nat} (width : 0 < stride) (positive : 0 < k) :
    k ≤ bytes / stride - kept - 1 ↔ k*stride + (kept+1)*stride ≤ bytes := by
  rw [← Nat.add_mul, ← Nat.le_div_iff_mul_le width]
  omega

/-- Exact finite-domain meaning of the real operation for a captured source family. -/
theorem advanceLeadingPath_accepts (read : advanceFamily src = .ok a) :
    (advanceLeadingPath src).isOk ↔
      ∃ k, 1 ≤ k ∧ k ≤ a.lastStart ∧ (a.atStart k).isSome := by
  rw [← AdvanceFamily.actual_hits]
  unfold advanceLeadingPath advanceWithAnchor
  simp only [read, Bind.bind, Except.bind]
  cases ((1 : Nat)...=a.lastStart).iter.findSome? a.atStart <;> rfl

theorem AdvanceFamily.plan_licenses {a : AdvanceFamily} (plan : a.plan k = some ws) :
    ∃ reads, a.demands k = some (ws,reads) ∧ Licensed a.src ws reads := by
  unfold AdvanceFamily.plan at plan
  cases h : a.demands k with
  | none => simp [h] at plan
  | some d =>
    rcases d with ⟨w,r⟩
    by_cases l : Licensed a.src w r <;> simp [h,l,guard,pure,Alternative.failure] at plan
    subst ws
    exact ⟨r,rfl,l⟩
end Patchelf.Elf.ClassView

namespace Patchelf.Elf.ClassView
open Std

/-- The executable retains the first satisfactory representation in ascending order. -/
theorem AdvanceFamily.first_confirmed (a : AdvanceFamily) :
    ((1 : Nat)...=a.lastStart).iter.findSome? a.atStart = some out ↔
      ∃ earlier k later, ((1 : Nat)...=a.lastStart).toList = earlier ++ k :: later ∧
        a.atStart k = some out ∧ ∀ j ∈ earlier, a.atStart j = none := by
  rw [← Iter.findSome?_toList, List.findSome?_eq_some_iff]
  rfl
end Patchelf.Elf.ClassView
