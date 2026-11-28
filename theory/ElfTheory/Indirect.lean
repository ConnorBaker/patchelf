import Editor.StringPool

namespace ElfTheory.Indirect

/-- Bounded byte spelling at a string-table offset (ELF gABI §4). -/
def spelling (pool : ByteArray) (i : Nat) : Option ByteArray :=
  (Editor.StringPool.lookup pool i).toOption

/-- Appending bytes preserves every original successful bounded lookup. -/
theorem spelling_retained (tail : ByteArray) (h : spelling pool i = some name) :
    spelling (pool ++ tail) i = some name := by
  cases old : Editor.StringPool.lookup pool i with
  | error e => simp [spelling,old,Except.toOption] at h
  | ok _ => simpa [spelling,Editor.StringPool.retained _ _ old,old,Except.toOption] using h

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
  have read : Editor.StringPool.lookup p i = .ok name := by
    cases e : Editor.StringPool.lookup p i <;> simp_all [spelling,Except.toOption]
  obtain ⟨bounds,word⟩ := Editor.StringPool.lookup_wire read
  have same := congrArg (fun b : ByteArray => b.data[0]?) word
  have start : i < p.size := by omega
  have first : 0 < min (i+(name.size+1)) p.data.size - i := by simp; omega
  simp only [ByteArray.data_extract,ByteArray.data_push,Array.getElem?_extract_of_lt first,
    Nat.add_zero,Array.getElem?_push,ByteArray.size_data] at same
  by_cases empty : name.size = 0
  · simpa [empty,start,ByteArray.getElem_eq_getElem_data] using same
  · simpa [ByteArray.getElem_eq_getElem_data,start,Nat.pos_of_ne_zero empty,Ne.symm empty] using same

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

/-- A bounded spelling is the ordinary first-NUL reading with its terminator
    inside this particular pool. Different consumers may select different pools. -/
theorem spelling_extract_iff {src name : ByteArray} {pos len i : Nat} :
    spelling (src.extract pos (pos+len)) i = some name ↔
      Editor.StringPool.lookup src (pos+i) = .ok name ∧ i+name.size < len := by
  simp only [spelling,Editor.StringPool.lookup,Editor.StringPool.scan,
    ByteArray.data_extract,Array.toList_extract,List.extract_eq_take_drop,List.drop_take,
    List.drop_drop,List.findIdx?_take]
  cases h : (src.data.toList.drop (pos+i)).findIdx? (· == 0) with
  | none => simp [Except.toOption]
  | some k =>
    have lt := (List.findIdx?_eq_some_iff_getElem.mp h).1
    simp only [List.length_drop,Array.length_toList,ByteArray.size_data] at lt
    by_cases fits : k < len-i
    · simp [Option.guard,fits,Except.toOption,ByteArray.extract_extract]
      grind [ByteArray.size_extract]
    · simp [Option.guard,fits,Except.toOption]
      grind [ByteArray.size_extract]

/-- For two views of one origin, the shorter extent decides simultaneous successful spelling. -/
theorem spelling_extract_min {src : ByteArray} {start a b i : Nat} {name : ByteArray} :
    spelling (src.extract start (start + min a b)) i = some name ↔
      spelling (src.extract start (start+a)) i = some name ∧
      spelling (src.extract start (start+b)) i = some name := by
  simp only [spelling_extract_iff,Nat.lt_min]
  grind

/-- Space to store the distinct requested byte spellings together, with a NUL per
    maximal spelling. Each proper suffix shares its longer spelling's terminator. -/
def suffixBytes (names : List ByteArray) : Nat :=
  let distinct := names.eraseDups
  let maximal := distinct.filter fun x => !distinct.any fun y =>
    x.size < y.size && y.extract (y.size - x.size) y.size == x
  (maximal.map (fun x => x.size+1)).sum

end ElfTheory.Indirect
