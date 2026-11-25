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

end ElfTheory.Indirect
