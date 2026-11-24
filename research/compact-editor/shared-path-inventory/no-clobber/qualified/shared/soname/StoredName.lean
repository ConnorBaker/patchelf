import Editor.StringPool

open Editor.StringPool

/-- Every original string reference still reads from the enlarged pool.
    A reader of the new numeric operand obtains the original pool length. -/
theorem retainedSONAME {pool old name : ByteArray} {oldIndex : Nat}
    (readOld : lookup pool oldIndex = .ok old) (clean : 0 ∉ name.data) (preferred : Nat) :
    let chosen := internAt pool preferred name clean true
    chosen.index = pool.size ∧ chosen.bytes = pool ++ name.push 0 ∧
    lookup chosen.bytes oldIndex = .ok old ∧ lookup chosen.bytes chosen.index = .ok name :=
  ⟨rfl, rfl, retained pool (name.push 0) readOld, allocated pool name clean⟩
