import Editor.DynamicPrefixProof
import Batteries.Tactic.OpenPrivate

open Editor Editor.Header Editor.Dynamic
open private scan_skip scan_frame cell_left cell_right from Editor.DynamicPrefixProof

namespace RootSuffix

/-- Last DT_RUNPATH as used by linked-reader.c, at a specified root and resolved string table.
Both absence and a stored empty spelling print as empty. -/
def atRoot (f : Format) (table pool : ByteArray) : Except String ByteArray := do
  let names := nameLines 29 pool (← wordsIn f table)
  names.getLast?.getD (.ok .empty)

/-- Under a shared table, the later root must itself elect the requested nonempty spelling.
That same suffix election suffices at the earlier root regardless of its additional rows. -/
theorem joint_iff (f : Format) (pre suffix pool request : ByteArray) (xs ys : List WordRow) (n : Nat)
    (nonempty : request ≠ .empty)
    (start : pre.size = xs.length * (2*f.width)) (span : suffix.size = n * (2*f.width))
    (active : ∀ r ∈ xs, r.1 ≠ 0) (cells : ∀ j (h : j < xs.length), cellAt f pre j = .ok xs[j])
    (source : wordsIn f suffix = .ok ys) :
    (atRoot f (pre++suffix) pool, atRoot f suffix pool) = (.ok request,.ok request) ↔
      (nameLines 29 pool ys).getLast? = some (.ok request) := by
  have whole : wordsIn f (pre++suffix) = .ok (xs++ys) := by
    rw [words_of_scan _ _ (xs.length+n) (by simp [start,span,Nat.add_mul]),
        scan_skip f _ xs n 0 [] active]
    · rw [words_of_scan _ _ _ span] at source
      simpa using scan_frame f suffix (pre++suffix) n n 0 xs.length [] xs.reverse ys source
        (by omega) (fun k _ => by simpa using cell_right f pre suffix xs.length k start)
    · intro j hj
      rw [Nat.zero_add,cell_left _ _ _ _ (start ▸ Nat.mul_le_mul_right _ hj),cells]
  have names : nameLines 29 pool (xs++ys) = nameLines 29 pool xs ++ nameLines 29 pool ys := by
    simp [nameLines,List.filterMap_append]
  simp only [atRoot,whole,source,bind,Except.bind,names,List.getLast?_append]
  cases (nameLines 29 pool ys).getLast? with
  | none => simp [Ne.symm nonempty]
  | some v => simp

end RootSuffix
