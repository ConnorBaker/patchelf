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


private theorem terminatesBy (b : ByteArray) (lo i stop : Nat) (h₀ : lo ≤ i)
    (hi : i ≤ stop) (hs : b[stop]? = some 0) :
    ∃ raw, StringTable.findNullFrom b lo i = some raw ∧ lo + raw.size ≤ stop := by
  obtain ⟨fit,eq⟩ := getElem?_eq_some_iff.mp hs
  rw [StringTable.findNullFrom.eq_def, dif_pos (by omega)]
  split
  · refine ⟨_, rfl, ?_⟩
    simp only [ByteArray.size_extract]
    omega
  · rename_i nz
    have ne : i ≠ stop := fun h => nz (by subst i; exact eq)
    exact terminatesBy b lo (i+1) stop (by omega) (by omega) hs
termination_by stop-i

/-- A known occurrence just after a terminator is reached by the actual
    whole-entry scan; an earlier duplicate may supply the returned offset. -/
private theorem scanBefore (pool : StringTable) (text : ByteArray) (i atPos : Nat)
    (ordered : i ≤ atPos) (boundary : 0 < atPos → pool.bytes[atPos-1]? = some 0)
    (read : pool.lookup atPos = some text) :
    ∃ j, StringTable.findOffsetOf.loop pool text i = some j ∧ pool.lookup j = some text := by
  have valid : atPos < pool.bytes.size := by
    by_cases h : atPos < pool.bytes.size
    · exact h
    · simp [StringTable.lookup, Nat.le_of_not_gt h] at read
  rw [StringTable.findOffsetOf.loop, dif_pos (by omega)]
  by_cases e : i = atPos
  · subst i
    have h := read
    simp [StringTable.lookup, Nat.not_le.mpr valid] at h
    exact ⟨atPos, by simp [h], read⟩
  · obtain ⟨raw,r,b⟩ := terminatesBy pool.bytes i i (atPos-1) (by omega) (by omega) (boundary (by omega))
    simp only [r]
    split
    · rename_i eq
      subst raw
      exact ⟨i,rfl,by simpa [StringTable.lookup,Nat.not_le.mpr (show i < pool.bytes.size by omega)] using r⟩
    · exact scanBefore pool text (i+raw.size+1) atPos (by omega) boundary read
termination_by atPos-i

private theorem ends (seed : ByteArray) (names : List ByteArray) (h : ∃ p : ByteArray, seed = p.push 0) :
    ∃ p : ByteArray, reserveNeededNames seed names = p.push 0 := by
  induction names generalizing seed with
  | nil => exact h
  | cons a as ih =>
    exact ih (seed ++ a.push 0) ⟨seed ++ a, by apply ByteArray.ext; change _ = (( _ ++ _ : ByteArray).data).push 0; rw [ByteArray.data_append,ByteArray.data_append]; exact Array.append_push ..⟩

/-- An independently bounded original request with no embedded NUL supplies the
    actual stored-row selector, including when the old pool has earlier duplicates. -/
theorem neededSelector (pool path after name : ByteArray) (names : List ByteArray) (h : name ∈ names)
    (clean : StringTable.findNullFrom name 0 0 = none) :
    let table := StringTable.mk (pool ++ (reserveNeededNames (path.push 0) names ++ after))
    ∃ j, table.findOffsetOf name = some j ∧ table.lookup j = some name := by
  obtain ⟨left,right,rfl⟩ := List.append_of_mem h
  let seed := reserveNeededNames (path.push 0) left
  obtain ⟨old,hend⟩ := ends (path.push 0) left ⟨path,rfl⟩
  obtain ⟨r,hr⟩ := suffix (seed ++ name.push 0) right
  have e : reserveNeededNames (path.push 0) (left ++ name :: right) =
      (seed ++ name.push 0) ++ r := by
    simpa [reserveNeededNames,seed,List.foldl_append] using hr
  let head := pool ++ seed
  let tail := name.push 0 ++ (r ++ after)
  have shape : pool ++ (reserveNeededNames (path.push 0) (left ++ name :: right) ++ after) =
      head ++ tail := by simp only [e,head,tail,ByteArray.append_assoc]
  dsimp only
  rw [shape]
  apply scanBefore _ _ 0 head.size (by omega)
  · intro _
    have eh : head = (pool ++ old).push 0 := by
      dsimp [head,seed]
      rw [hend]
      apply ByteArray.ext; change _ = (( _ ++ _ : ByteArray).data).push 0; rw [ByteArray.data_append,ByteArray.data_append]; exact Array.append_push ..
    rw [eh]
    let x := pool ++ old
    change (x.push 0 ++ tail)[(x.push 0).size-1]? = some 0
    simp only [ByteArray.size_push,Nat.add_one_sub_one]
    rw [getElem?_pos _ _ (by simp; omega),ByteArray.getElem_append_left (by simp)]
    exact congrArg some Array.getElem_push_eq
  · simpa [tail,clean] using atCell head name (r ++ after)

#print axioms neededSelector
end Patchelf.CLI.ForeignCompound
