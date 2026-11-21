import Preparation
open Patchelf Elf ClassView
namespace PoolAppend

theorem singletonContinuation (motive : Array Nat → Sort u) (indices : Array Nat) (pick : indices=#[i])
    (ok : (j : Nat) → motive #[j]) (bad : (xs : Array Nat) → motive xs) :
    uniqueIndex.match_3 motive indices ok bad = pick.symm ▸ ok i := by
  subst indices
  rfl

theorem oneOwner (indices : Array Nat) (pick : indices=#[i])
    (ok : Nat → Except String α) (bad : Array Nat → Except String α) :
    uniqueIndex.match_3 (fun _ => Except String α) indices ok bad = ok i := by
  subst indices
  rfl

theorem emptyOwner (ok : Nat → Except String α) (bad : Array Nat → Except String α) :
    uniqueIndex.match_3 (fun _ => Except String α) #[] ok bad = bad #[] := rfl
end PoolAppend
