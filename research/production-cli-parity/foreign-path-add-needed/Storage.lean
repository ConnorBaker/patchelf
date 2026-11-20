import Patchelf.CLI.Flags

namespace Patchelf.CLI.ForeignCompound
open Patchelf.Elf

private theorem suffix (seed : ByteArray) (names : List ByteArray) :
    ∃ rest, reserveNeededNames seed names = seed ++ rest := by
  induction names generalizing seed with
  | nil => exact ⟨{}, by simp [reserveNeededNames]⟩
  | cons a as ih =>
    obtain ⟨r,hr⟩ := ih (seed ++ a.push 0)
    exact ⟨a.push 0 ++ r, hr.trans ByteArray.append_assoc⟩

private theorem atCell (left name right : ByteArray) :
    (StringTable.mk (left ++ (name.push 0 ++ right))).lookup left.size =
      some ((StringTable.findNullFrom name 0 0).getD name) := by
  apply StringTable.lookup_of_stored_bytes
  have e := ByteArray.extract_append_size_add (a := left) (b := name.push 0 ++ right)
    (i := 0) (j := name.size + 1)
  simpa [Nat.add_assoc] using e.trans (ByteArray.extract_append_eq_left (by simp))

/-- The first field of an allocation supplies the requested loader-visible
    C string even when the counted path itself includes a terminator. -/
theorem pathLookup (pool path after : ByteArray) (names : List ByteArray) :
    (StringTable.mk (pool ++ (reserveNeededNames (path.push 0) names ++ after))).lookup pool.size =
      some ((StringTable.findNullFrom path 0 0).getD path) := by
  obtain ⟨r,hr⟩ := suffix (path.push 0) names
  rw [hr,ByteArray.append_assoc]
  apply atCell

/-- Each enrolled complete name has its own first-NUL read in the same emitted payload. -/
theorem neededLookup (pool path after name : ByteArray) (names : List ByteArray) (h : name ∈ names) :
    ∃ pos, (StringTable.mk (pool ++ (reserveNeededNames (path.push 0) names ++ after))).lookup pos =
      some ((StringTable.findNullFrom name 0 0).getD name) := by
  obtain ⟨left,right,rfl⟩ := List.append_of_mem h
  let seed := reserveNeededNames (path.push 0) left
  obtain ⟨r,hr⟩ := suffix (seed ++ name.push 0) right
  have e : reserveNeededNames (path.push 0) (left ++ name :: right) =
      (seed ++ name.push 0) ++ r := by
    simpa [reserveNeededNames,seed,List.foldl_append] using hr
  refine ⟨(pool ++ seed).size, ?_⟩
  rw [e]
  simpa only [ByteArray.append_assoc] using atCell (pool ++ seed) name (r ++ after)

#print axioms pathLookup
#print axioms neededLookup
end Patchelf.CLI.ForeignCompound
