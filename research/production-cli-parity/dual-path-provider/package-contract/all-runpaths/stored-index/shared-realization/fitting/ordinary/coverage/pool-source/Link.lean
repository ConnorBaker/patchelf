import Schedule
open Patchelf.Elf Patchelf
namespace Patchelf.Elf.ClassView.MappedPathSet.PoolSource
set_option pp.deepTerms false
private theorem step (x : Except String β) (a : β → Except String α) (b : β → Except String γ)
    (k : γ → Except String α) (same : ∀ v, a v = (b v >>= k)) :
    (x >>= a) = ((x >>= b) >>= k) := by rw [bind_assoc]; exact congrArg (x >>= ·) (funext same)

theorem reach (k : Plan → Except String α) : withPlan k src source raw force =
    (select src source raw force >>= k) := by
  delta select withPlan
  simp (config := {iota := false}) only
  cases h : source.linked[0]? with
  | none => rfl
  | some base =>
    generalize (Array.range source.view.segments.size).filter (fun i =>
      (source.view.segments[i]?).any (·.kind == 1) && source.view.format.field src source.view.format.program (source.view.phBase i) .flags &&& 6 == 4) = loads
    obtain ⟨xs⟩ := loads
    rcases xs with _ | ⟨load, _ | ⟨_, _⟩⟩
    all_goals
      repeat' first | rfl | apply step; intro v
end Patchelf.Elf.ClassView.MappedPathSet.PoolSource
