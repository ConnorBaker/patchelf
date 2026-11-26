import DedicatedDirectory
import Editor.Section
import Init.Data.Slice.Array.Lemmas

namespace DedicatedLabels
open Editor Editor.Header DedicatedDirectory

private theorem absent {ss : Array Entry} {pool target : ByteArray}
    (names : ∀ r ∈ (ss.toSubarray 1).toList, ∃ v, StringPool.lookup pool r.nameIndex = .ok v ∧ v ≠ target) :
    Section.Scope.lookup? (ss,pool) target = .ok none := by
  simp only [Section.Scope.lookup?,Subarray.forIn_eq_forIn_toList]
  generalize (ss.toSubarray 1).toList = rows at *
  induction rows with
  | nil => rfl
  | cons r tail ih =>
    obtain ⟨v,read,miss⟩ := names r (.head _)
    specialize ih fun t h => names t (.tail _ h)
    simpa [List.forIn_cons,read,miss,bind,pure,Except.bind,Except.pure] using ih

/-- The section reader sees the null row's name at index zero and the original
    name of each surviving section. These original label reads suffice for absence. -/
theorem absent_after (ss : Array Entry) (base : Nat) (pool target : ByteArray)
    (zero : ∃ v, StringPool.lookup pool 0 = .ok v ∧ v ≠ target)
    (other : ∀ r ∈ ss.toList.drop 1, r.base ≠ base →
      ∃ v, StringPool.lookup pool r.nameIndex = .ok v ∧ v ≠ target) :
    Section.Scope.lookup? (erasedRows base ss,pool) target = .ok none := by
  apply absent
  intro r hr
  change r ∈ ((erasedRows base ss)[1...*]).toList at hr
  simp only [Array.toList_mkSlice_rci,erasedRows,Array.toList_map,← List.map_drop,List.mem_map] at hr
  obtain ⟨s,mem,rfl⟩ := hr
  split
  · exact zero
  · exact other s mem ‹_›

def misses (pool target : ByteArray) (index : Nat) :=
  (StringPool.lookup pool index).toOption.any (· != target)

def unmatched (ss : Array Entry) (base : Nat) (pool target : ByteArray) :=
  misses pool target 0 && (ss.toList.drop 1).all fun r => r.base == base || misses pool target r.nameIndex

private theorem name_of_miss (h : misses pool target i) : ∃ v, StringPool.lookup pool i = .ok v ∧ v ≠ target := by
  cases e : StringPool.lookup pool i <;> simp_all [misses,Except.toOption]

theorem unmatched_absent (h : unmatched ss base pool target) :
    Section.Scope.lookup? (erasedRows base ss,pool) target = .ok none := by
  obtain ⟨zero,other⟩ := (by simpa only [unmatched,Bool.and_eq_true,List.all_eq_true] using h :
    misses pool target 0 = true ∧ ∀ r ∈ ss.toList.drop 1, (r.base == base || misses pool target r.nameIndex) = true)
  apply absent_after _ _ _ _ (name_of_miss zero)
  intro r member different
  exact name_of_miss (by simpa [different] using other r member)

/-- For every other label, a retired slot that missed before and misses at
    index zero neither masks a later match nor changes a preceding failure. -/
theorem lookup_preserved (ss : Array Entry) (base : Nat) (pool label : ByteArray)
    (zero : misses pool label 0)
    (retired : ∀ r ∈ ss.toList.drop 1, r.base = base → misses pool label r.nameIndex) :
    Section.Scope.lookup? (erasedRows base ss,pool) label = Section.Scope.lookup? (ss,pool) label := by
  have indices (xs : Array Entry) : (xs.toSubarray 1).toList = xs.toList.drop 1 := by
    change (xs[1...*]).toList = _
    exact Array.toList_mkSlice_rci
  simp only [Section.Scope.lookup?,Subarray.forIn_eq_forIn_toList,indices,erasedRows,Array.toList_map,← List.map_drop]
  generalize ss.toList.drop 1 = rows at retired ⊢
  induction rows with
  | nil => rfl
  | cons r rows ih =>
    have tail := ih fun s h => retired s (.tail _ h)
    by_cases atRow : r.base = base
    · obtain ⟨old,rd,ne⟩ := name_of_miss (retired r (.head _) atRow)
      obtain ⟨new,rd',ne'⟩ := name_of_miss zero
      simpa [List.forIn_cons,atRow,blank,rd,rd',ne,ne',bind,pure,Except.bind,Except.pure] using tail
    · simp only [List.map_cons,List.forIn_cons,atRow,ite_false]
      cases StringPool.lookup pool r.nameIndex with
      | error => rfl
      | ok n => by_cases k : n = label <;> simp_all [bind,pure,Except.bind,Except.pure]

end DedicatedLabels
