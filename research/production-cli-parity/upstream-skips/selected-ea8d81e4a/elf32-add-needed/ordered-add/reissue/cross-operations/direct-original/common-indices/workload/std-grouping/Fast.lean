import Bucket
import Std.Data.HashMap.Lemmas

namespace Patchelf.CLI.NeededIndex
open Patchelf.Elf ClassView StoredNeeded

def keys : List Nat → Std.HashMap Nat Unit → List Nat → List Nat
  | [], _, acc => acc.reverse
  | p :: ps, seen, acc => if seen.contains p then keys ps seen acc else keys ps (seen.insert p ()) (p :: acc)

theorem keys_eq (xs : List Nat) (seen : Std.HashMap Nat Unit) (acc : List Nat)
    (ok : ∀ p, seen.contains p = acc.any (p == ·)) :
    keys xs seen acc = List.eraseDupsBy.loop (· == ·) xs acc := by
  induction xs generalizing seen acc with
  | nil => rfl
  | cons p ps ih =>
    simp only [keys, List.eraseDupsBy.loop, ← ok p]
    cases seen.contains p <;> simp
    · apply ih
      intro n
      simp [Std.HashMap.contains_insert, ok]
      grind
    · exact ih _ _ ok

theorem keys_first (ds : List Demand) :
    keys (ds.map Prod.fst) ∅ [] = (ds.map Prod.fst).eraseDups :=
  keys_eq _ _ _ (by simp)

def fastSolve (src : ByteArray) (f : Format) (ds : List Demand) (holds : List Span) : Except String Words := do
  let groups := ds.groupByKey Prod.fst
  (keys (ds.map Prod.fst) ∅ []).mapM fun p => do
    let a::bs := (groups[p]?.getD []).map Prod.snd | throw "no dependency slot"
    let cell := f.dynamic.locate .value p
    let hold := holds.any fun s => s.pos ≤ cell.pos && cell.pos + cell.len ≤ s.pos + s.len
    let some n := choose a bs (f.read src cell.pos cell.len) hold | throw "no common dependency index"
    f.stringWord src p 1 n

theorem fast_exact : fastSolve src f ds holds = solve src f ds holds := by
  simp only [fastSolve, solve, keys_first,bucket]
  rfl
end Patchelf.CLI.NeededIndex
