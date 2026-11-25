import ElfTheory.Dependent
import ElfTheory.Indirect

namespace ElfTheory.Reference
open Dependent Indirect

private theorem in_bounds (h : spelling pool i = some name) : i < pool.size := by
  by_cases inside : i < pool.size
  · exact inside
  · simp [spelling,Except.toOption,Editor.StringPool.lookup,ByteArray.findIdx?,ByteArray.findIdx?.loop,
        inside] at h

/-- The stored index may be any natural. Only successful readings have to be enumerated. -/
private def through [DecidableEq A] (c : C) (r : Nat → Option A) (bound : Nat)
    (inside : ∀ i a, r i = some a → i < bound) : Inverse (fun file : C → Nat => r (file c)) :=
  (Inverse.probe (.inl c)).bind (k := fun i _ => r i) (fun i => Inverse.fixed (r i))
    (List.range bound) (fun _ i a _ h => List.mem_range.mpr (inside i a h))

def inverse (pool : ByteArray) (c : C) : Inverse (fun file : C → Nat => spelling pool (file c)) :=
  through c (spelling pool) pool.size fun _ _ h => in_bounds h

/-- One enumeration suffices when both consumers use the same stored index. -/
def shared (left right : ByteArray) (c : C) :=
  through c (fun i => (spelling left i).bind fun a => (spelling right i).map (a,·)) left.size
    (fun _ _ h => (Option.bind_eq_some_iff.mp h).elim fun _ ha => in_bounds ha.1)

theorem shared_iff (left right x y : ByteArray) (c : C) (file : C → Nat) :
    Models ((shared left right c).compile (x,y)) file ↔
      Models (both ((inverse left c).compile x) ((inverse right c).compile y)) file := by
  rw [(shared left right c).exact_iff,models_both,(inverse left c).exact_iff,(inverse right c).exact_iff]
  simp [Option.bind_eq_some_iff,Option.map_eq_some_iff]

-- The first pool reads "a" at 1 and 3. In the second, "b" is at 3 and "z" at 5.
private def requests (want : UInt8) :=
  (shared ⟨#[0,97,0,97,0,101,0]⟩ ⟨#[0,99,0,98,0,122,0]⟩ ()).compile (⟨#[97]⟩,⟨#[want]⟩)

#guard (solve? (requests 98) (fun _ => 0)).map (· ()) == some 3
#guard (solve? (requests 122) (fun _ => 0)).isNone

-- Four valid offsets in each pool give sixteen conjunctions, but four shared witnesses.
#guard Id.run do
  let pool := ByteArray.mk #[0,0,0,0]
  let one := (inverse pool ()).compile .empty
  return (both one one).length == 16 && ((shared pool pool ()).compile (.empty,.empty)).length == 4

end ElfTheory.Reference
