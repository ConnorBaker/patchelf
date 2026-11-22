import RoleElection
open Patchelf.Elf ClassView OrdinaryNames
namespace CoupledNames
theorem electedView (b : ByteArray) (parsed : view b=.ok v) :
    Holds (pathNameSource b) (fun o => ∀ t, o=some t → t.view=v) := by
  unfold pathNameSource pathNameSourceFor
  cases h : identify (b.extract 0 16) with
  | error => exact pureH (by simp)
  | ok f =>
    simp only [pure_bind]
    split
    · exact pureH (by simp)
    · apply bindGot; intro v2 selected
      cases (Except.ok.inj (parsed.symm.trans selected))
      apply bindRight; intro pair
      split
      · apply bindRight; intro worlds
        apply bindRight; intro roles
        exact pureH (by intro t ht; cases ht; rfl)
      · exact pureH (by intro t ht; cases ht; rfl)
end CoupledNames
