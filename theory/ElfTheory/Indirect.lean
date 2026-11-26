import Editor.StringPool

namespace ElfTheory.Indirect

/-- Bounded byte spelling at a string-table offset (ELF gABI §4). -/
def spelling (pool : ByteArray) (i : Nat) : Option ByteArray :=
  (Editor.StringPool.lookup pool i).toOption

/-- Moving a pool behind a prefix and rebasing its reference preserve the same reading. -/
theorem spelling_shift (pre pool : ByteArray) (i : Nat) :
    spelling (pre ++ pool) (pre.size + i) = spelling pool i :=
  congrArg Except.toOption (Editor.StringPool.lookup_shift pre pool i)

/-- For st_name, zero denotes an unnamed symbol (ELF gABI §5.1). -/
def symbolName (pool : ByteArray) (i : Nat) : Option (Option ByteArray) :=
  if i = 0 then some none else some <$> spelling pool i

/-- The inverse image consists of all admissible offsets reading the requested spelling. -/
def OccursAt (pool name : ByteArray) (admit : Nat → Bool) (i : Nat) : Prop :=
  i < pool.size ∧ admit i ∧ spelling pool i = some name

/-- Ascending order selects one representative. Repeated lookups can rescan a long
    NUL-terminated suffix quadratically when a requested spelling is absent. -/
def choose? (pool name : ByteArray) (admit : Nat → Bool := fun _ => true) : Option Nat :=
  (List.range pool.size).find? fun i => admit i && spelling pool i == some name

theorem choose?_isSome :
    (choose? pool name admit).isSome ↔ ∃ i, OccursAt pool name admit i := by
  simp [choose?, List.find?_isSome, OccursAt]

theorem chosen (h : choose? pool name admit = some i) : OccursAt pool name admit i :=
  ⟨List.mem_range.mp (List.mem_of_find?_eq_some h), by
    simpa using List.find?_some h⟩

theorem symbolName_eq_named :
    symbolName pool i = some (some name) ↔ i ≠ 0 ∧ spelling pool i = some name := by
  by_cases h : i = 0 <;> simp [symbolName, h]

theorem namedSymbol_iff :
    (choose? pool name (· != 0)).isSome ↔ ∃ i < pool.size, symbolName pool i = some (some name) := by
  simp [choose?_isSome, OccursAt, symbolName_eq_named]

private theorem first_byte (h : spelling p i = some name) :
    p[i]? = some (name[0]?.getD 0) := by
  simp only [spelling,Editor.StringPool.lookup,Editor.StringPool.scan] at h
  cases c : (p.data.toList.drop i).findIdx? (· == 0) with
  | none => simp [c,Except.toOption] at h
  | some k =>
    have ⟨lt,zero,_⟩ := List.findIdx?_eq_some_iff_getElem.mp c
    simp only [List.length_drop,Array.length_toList,ByteArray.size_data] at lt
    have stop : i+k < p.size := by omega
    have start : i < p.size := by omega
    simp [c,Except.toOption] at h
    subst name
    cases k with
    | zero =>
      simp [List.getElem_drop,← ByteArray.getElem_eq_getElem_data] at zero
      simp [start,zero]
    | succ k =>
      have fits : 0 < (p.extract i (i+(k+1))).size := by
        simp [ByteArray.size_extract,Nat.min_eq_left (Nat.le_of_lt stop)]
      rw [getElem?_pos (p.extract i (i+(k+1))) 0 fits]
      simp [start,ByteArray.getElem_extract]
private theorem terminated_total (pre : ByteArray) {i : Nat} (hi : i < (pre.push 0).size) :
    ∃ name, spelling (pre.push 0) i = some name := by
  have bound : i ≤ pre.data.toList.length := by simpa using Nat.le_of_lt_succ (by simpa using hi : i < pre.size + 1)
  simp only [spelling,Editor.StringPool.lookup,Editor.StringPool.scan,ByteArray.data_push,
    Array.toList_push, List.drop_append_of_le_length bound, List.findIdx?_append]
  cases (pre.data.toList.drop i).findIdx? (· == 0) <;> simp [Except.toOption]

/-- Preserving every old valid index in a NUL-terminated source fixes every original byte.
    A longer representation may supply new spellings after this prefix. -/
theorem bytes_of_all_spellings (pre out : ByteArray)
    (keep : ∀ i x, spelling (pre.push 0) i = some x → spelling out i = some x) :
    ∀ i < (pre.push 0).size, out[i]? = (pre.push 0)[i]? := by
  intro i hi
  obtain ⟨x,h⟩ := terminated_total pre hi
  exact (first_byte (keep i x h)).trans (first_byte h).symm

theorem eq_of_all_spellings (pre out : ByteArray) (size : out.size = (pre.push 0).size)
    (keep : ∀ i x, spelling (pre.push 0) i = some x → spelling out i = some x) :
    out = pre.push 0 := by
  apply ByteArray.ext_getElem size
  intro i ho hp
  have same := bytes_of_all_spellings pre out keep i hp
  simpa only [getElem?_pos out i ho,getElem?_pos (pre.push 0) i hp, Option.some.injEq] using same

private theorem spelling_widen {src : ByteArray} {start a b i : Nat} {name : ByteArray}
    (h : a ≤ b) (old : spelling (src.extract start (start+a)) i = some name) :
    spelling (src.extract start (start+b)) i = some name := by
  rw [ByteArray.extract_eq_extract_append_extract (start+a) (by omega) (by omega)]
  cases read : Editor.StringPool.lookup (src.extract start (start+a)) i with
  | error e => simp [spelling, read, Except.toOption] at old
  | ok v => simpa only [spelling, Editor.StringPool.retained _ _ read, read, Except.toOption] using old

/-- For two views of one origin, the shorter extent decides simultaneous successful spelling. -/
theorem spelling_extract_min {src : ByteArray} {start a b i : Nat} {name : ByteArray} :
    spelling (src.extract start (start + min a b)) i = some name ↔
      spelling (src.extract start (start+a)) i = some name ∧
      spelling (src.extract start (start+b)) i = some name := by
  refine ⟨fun h => ⟨spelling_widen (Nat.min_le_left ..) h, spelling_widen (Nat.min_le_right ..) h⟩, ?_⟩
  rintro ⟨left,right⟩
  rcases Nat.le_total a b with h | h
  · simpa [Nat.min_eq_left h] using left
  · simpa [Nat.min_eq_right h] using right

/-- Space to store the distinct requested byte spellings together, with a NUL per
    maximal spelling. Each proper suffix shares its longer spelling's terminator. -/
def suffixBytes (names : List ByteArray) : Nat :=
  let distinct := names.eraseDups
  let maximal := distinct.filter fun x => !distinct.any fun y =>
    x.size < y.size && y.extract (y.size - x.size) y.size == x
  (maximal.map (fun x => x.size+1)).sum

end ElfTheory.Indirect
