import CallableLookup

namespace CallableLookup.CommonBucket
open Patchelf.Elf

/-- The requested object-local export, independent of its hash encoding. -/
def requested (r : One) (q : ByteArray) : Option Nat :=
  if q = r.name then some r.value else none

def terminal (r : One) := gnuHash r.name ||| 1

/-- Each role retains its own name and address and consults the same single table. -/
def view (word : UInt32) (r : One) : One :=
  {r with shift := 6, bloom := 2^64-1, heads := #[1], chain := word.toNat}

def table (word : UInt32) : GnuHashTable :=
  {symndx := 1, shift2 := 6, bloom := #[0xffffffffffffffff], buckets := #[1], chain := #[word]}

def choose (a b : One) : Option UInt32 :=
  if (gnuHash a.name).toNat / 2 = (gnuHash b.name).toNat / 2 then some (terminal a) else none

theorem realizes (a b : One) (h : (gnuHash b.name).toNat / 2 = (gnuHash a.name).toNat / 2) :
    ∀ q, (view (terminal a) b).lookup q = requested b q := by
  intro q
  by_cases same : q = b.name
  · subst q
    have bits (i : Nat) : (2^64-1).testBit (i % 64) = true := by
      rw [Nat.testBit_two_pow_sub_one]
      exact decide_eq_true (Nat.mod_lt _ (by decide))
    have high : (terminal a).toNat / 2 = (gnuHash b.name).toNat / 2 := by
      simp [terminal, Nat.or_div_two, h]
    simp [One.lookup, view, requested, bits, high, Nat.mod_one]
  · exact ((view (terminal a) b).miss same).trans (by simp [requested, same])

theorem choose_sound (ok : choose a b = some word) :
    (∀ q, (view word a).lookup q = requested a q) ∧
    (∀ q, (view word b).lookup q = requested b q) := by
  unfold choose at ok
  split at ok
  next eq => cases ok; exact ⟨realizes a a rfl, realizes a b eq.symm⟩
  next => contradiction

/-- Necessity allows arbitrary bloom/buckets in the competing realization, as
    long as both one-symbol lookups must use the same terminal chain word. -/
theorem feasible_iff (a b : One) :
    (∃ x y : One, x.chain = y.chain ∧
      (∀ q, x.lookup q = requested a q) ∧ (∀ q, y.lookup q = requested b q)) ↔
    (choose a b).isSome := by
  constructor
  · rintro ⟨x,y,eq,hx,hy⟩
    have left : x.lookup a.name = some a.value := by simp [hx, requested]
    have right : y.lookup b.name = some b.value := by simp [hy, requested]
    simp [choose, shared_chain x y eq left right]
  · intro h
    obtain ⟨word, chosen⟩ := Option.isSome_iff_exists.mp h
    exact ⟨view word a, view word b, rfl, choose_sound chosen⟩

end CallableLookup.CommonBucket
