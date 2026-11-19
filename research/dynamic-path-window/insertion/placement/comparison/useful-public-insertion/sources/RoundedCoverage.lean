import Std.Tactic

namespace ElfDenotation.RoundedCoverage

/-- The nominal test and three rounded checks in InsertionContext.observe.
The bounds are unbounded naturals, just as in the executable observer. -/
def covered (page lo hi address size : Nat) : Prop :=
  lo / page * page ≤ address ∧ address + size ≤ hi / page * page

theorem registered_coverage (lo hi address size : Nat) :
    ((lo ≤ address ∧ address + size ≤ hi) ∧
      covered 4096 lo hi address size ∧ covered 16384 lo hi address size ∧
      covered 65536 lo hi address size) ↔
    lo ≤ address ∧ address + size ≤ hi / 65536 * 65536 := by
  unfold covered
  omega

/-- Boolean permission guards projected from the caller. Its page observations
also return the individual rounded coordinates and perform separate PHT reads. -/
theorem projected_guards (lo hi address size : Nat) :
    ((lo ≤ address && address+size ≤ hi) &&
      [4096,16384,65536].all (fun page : Nat =>
        lo/page*page ≤ address && address+size ≤ hi/page*page)) = true ↔
      lo ≤ address ∧ address+size ≤ hi/65536*65536 := by
  simpa [List.all_cons, Bool.and_eq_true, covered, and_assoc] using
    registered_coverage lo hi address size

/-- Dropping the nominal lower bound admits a DYNAMIC before nominal RELRO. -/
example : covered 4096 1 65536 0 1 ∧ covered 16384 1 65536 0 1 ∧
    covered 65536 1 65536 0 1 ∧ ¬ (1 ≤ (0 : Nat)) := by unfold covered; decide

/-- Omitting the largest registered page admits a range past its seal. -/
example : covered 4096 0 81920 65536 1 ∧ covered 16384 0 81920 65536 1 ∧
    ¬ covered 65536 0 81920 65536 1 := by unfold covered; decide

/-- Equal acceptance can still change the returned 4 KiB lower endpoint. -/
example : (∀ lo ∈ [65536,69632], lo ≤ (73728 : Nat) ∧ 73728+16 ≤ 131072/65536*65536) ∧
    (65536 : Nat)/4096*4096 ≠ 69632/4096*4096 := by
  simp
end ElfDenotation.RoundedCoverage
