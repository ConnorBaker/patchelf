import ForeignCheck
import CheckedWinners

open Patchelf.Elf
namespace Patchelf.Research.OrderedQuery

/-- On the actual output of either i386 replacement branch, every query observes the same
first elected row or the same absence, after interpreting requests with the declared renames. -/
theorem foreignReplace_winners {v : ClassView.View} (read : ClassView.view src = .ok v)
    (machine : v.linuxI386 src = true)
    (success : NeededReplacement.foreignReplace src pairs page = .ok dst) (name accept) :
    ∃ results, query src pairs name accept = .ok results ∧ query dst [] name accept = .ok results :=
  checked_winners (HashReach.foreignReplace_checked read machine success) name accept

end Patchelf.Research.OrderedQuery
