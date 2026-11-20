import Patchelf.Elf.Decode

namespace Patchelf.Elf.Decode

/-- Transport a fuel-bounded chain across a change of file positions and decoded values.
    The source invariant counts remaining records, including the current one. -/
theorem decodeChain_mapOn {old : Nat → α} {new : Nat → β}
    {oldNext : α → UInt32} {newNext : β → UInt32} (reindex : Nat → Nat) (f : α → β)
    (live : Nat → Nat → Prop) {fuel start : Nat} (initial : live fuel start)
    (read : ∀ n p, live (n+1) p → new (reindex p) = f (old p))
    (next : ∀ n p, live (n+2) p → newNext (f (old p)) = oldNext (old p))
    (step : ∀ n p, live (n+2) p → oldNext (old p) ≠ 0 →
      live (n+1) (p + (oldNext (old p)).toNat) ∧
        reindex (p + (oldNext (old p)).toNat) = reindex p + (oldNext (old p)).toNat) :
    decodeChain new newNext (reindex start) fuel = (decodeChain old oldNext start fuel).map f := by
  suffices loop : ∀ n p (acc : Array α), live n p →
      decodeChainLoop new newNext (reindex p) n (acc.map f) =
        (decodeChainLoop old oldNext p n acc).map f by
    simpa [decodeChain] using loop fuel start #[] initial
  intro n
  induction n with
  | zero => simp [decodeChainLoop]
  | succ n ih =>
    intro p acc hp
    rw [decodeChainLoop, decodeChainLoop, read n p hp]
    cases n with
    | zero =>
      simp [decodeChainLoop, Array.map_push]
    | succ n =>
      rw [next n p hp]
      by_cases hz : oldNext (old p) = 0
      · simp [hz, Array.map_push]
      · obtain ⟨reachable,position⟩ := step n p hp hz
        simpa [hz, position, Array.map_push] using ih _ (acc.push (old p)) reachable

/-- Expected records and their byte-relative links, read at the listed chain's own positions. -/
def ChainAt (decode : Nat → α) (next : α → UInt32) : Nat → List α → Prop
  | _, [] => True
  | p, [x] => decode p = x ∧ next x = 0
  | p, x :: y :: tail => decode p = x ∧ next x ≠ 0 ∧
      ChainAt decode next (p + (next x).toNat) (y :: tail)

theorem decodeChain_of_list {decode : Nat → α} {next : α → UInt32}
    {xs : List α} {start fuel : Nat} (nodes : ChainAt decode next start xs)
    (bound : xs.length ≤ fuel) (empty : xs = [] → fuel = 0) :
    decodeChain decode next start fuel = xs.toArray := by
  suffices loop : ∀ (acc : Array α), decodeChainLoop decode next start fuel acc =
      acc ++ xs.toArray by simpa [decodeChain] using loop #[]
  induction xs generalizing start fuel with
  | nil => simp [empty rfl, decodeChainLoop]
  | cons x xs ih =>
    cases fuel with
    | zero => simp at bound
    | succ n =>
      intro acc
      cases xs with
      | nil =>
        obtain ⟨head,stop⟩ := nodes
        simp [decodeChainLoop,head,stop]
      | cons y tail =>
        obtain ⟨head,live,rest⟩ := nodes
        rw [decodeChainLoop,head,if_neg live]
        rw [ih rest (Nat.le_of_succ_le_succ bound) (by simp)]
        apply Array.toList_inj.mp
        simp

/-- Concatenated wire encodings; each record may have its own byte width. -/
def pack (enc : α → ByteArray) : List α → ByteArray
  | [] => ByteArray.empty
  | x :: xs => enc x ++ pack enc xs

def PackedLinks (enc : α → ByteArray) (next : α → UInt32) : List α → Prop
  | [] => True
  | [x] => next x = 0
  | x :: y :: tail => next x ≠ 0 ∧ (next x).toNat = (enc x).size ∧
      PackedLinks enc next (y :: tail)

theorem decodeChain_packed (enc : α → ByteArray) (decode : ByteArray → Nat → α)
    (next : α → UInt32) (xs : List α) (pre post : ByteArray) (fuel : Nat)
    (read : ∀ x ∈ xs, ∀ a b : ByteArray, decode (a ++ enc x ++ b) a.size = x)
    (links : PackedLinks enc next xs) (bound : xs.length ≤ fuel)
    (empty : xs = [] → fuel = 0) :
    decodeChain (decode (pre ++ pack enc xs ++ post)) next pre.size fuel = xs.toArray := by
  apply decodeChain_of_list (bound := bound) (empty := empty)
  induction xs generalizing pre fuel with
  | nil => trivial
  | cons x xs ih =>
    have head := read x (by simp) pre (pack enc xs ++ post)
    simp only [pack,ByteArray.append_assoc] at head ⊢
    cases xs with
    | nil => exact ⟨head,links⟩
    | cons y tail =>
      obtain ⟨live,dist,rest⟩ := links
      refine ⟨head,live,?_⟩
      have ht := ih (pre ++ enc x) fuel (fun z hz => read z (List.mem_cons_of_mem _ hz))
        rest (by simp only [List.length_cons] at bound ⊢; omega) (by simp)
      simpa [ByteArray.append_assoc,ByteArray.size_append,dist] using ht

end Patchelf.Elf.Decode
