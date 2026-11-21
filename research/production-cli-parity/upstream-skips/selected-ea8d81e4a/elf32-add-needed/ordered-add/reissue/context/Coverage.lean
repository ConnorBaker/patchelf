import Patchelf.Elf.OrderedAdd
open Patchelf Elf ClassView OrderedAdd
namespace Reissue
/-- An initial reader retains its address and bounded terminator after any two
    accepted traversal checks, even when the intermediate DYNAMIC has moved. -/
theorem covered_trans {a b c : List Span} (ab : covered a b = true)
    (bc : covered b c = true) : covered a c = true := by
  simp only [covered, List.all_eq_true, List.any_eq_true, Bool.and_eq_true,
    beq_iff_eq, decide_eq_true_eq] at *
  intro q hq
  obtain ⟨r,hr,eqr,leqr⟩ := ab q hq
  obtain ⟨s,hs,eqs,lers⟩ := bc r hr
  exact ⟨s,hs,eqs.trans eqr,Nat.le_trans lers leqr⟩
end Reissue
