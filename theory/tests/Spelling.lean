import ElfTheory.Spelling

open ElfTheory Coordinates Dependent

-- The original index is 1 and its spelling is "a". An independent reader
-- retains the first three pool bytes. Only position 3 can hold "xy" and its NUL.
private def src : ByteArray := ⟨#[1,0,0,0,0,97,0,113,0,0]⟩
private def old (i : Nat) := src[i]?.getD 0
private def goal := "xy".toUTF8
private def choices := (Spelling.inverseAt 0 4 4 6).compile goal
private def keep (coords : List Nat) : Request Nat UInt8 := coords.map fun i => (.inl i,old i)
private def edit (keepAt : List Nat) := Dependent.solve? (both choices [keep keepAt]) old

#guard Spelling.readAt 0 4 4 6 old == some "a".toUTF8
#guard (edit [4,5,6]).map (fun f => (Word.valueAt f 0 4,Spelling.readAt 0 4 4 6 f,f 5)) ==
  some (3,some goal,97)
#guard (edit [4,5,6,0]).isNone      -- pin the old index
#guard (edit (List.range' 4 6)).isNone  -- pin the old spelling pool

-- The single physical byte is both an index and part of the pool.
-- Reading the empty name requires zero. Reading the byte 'x' and a
-- terminator cannot simultaneously satisfy the index at that position.
#guard (Dependent.solve? ((Spelling.inverseAt 0 1 0 1).compile .empty) old).map
  (fun f => (f 0,Spelling.readAt 0 1 0 1 f)) == some (0,some .empty)
#guard (Dependent.solve? ((Spelling.inverseAt 0 1 0 2).compile "x".toUTF8) old).isNone
#guard ((Spelling.inverseAt 0 4 4 6).compile ⟨#[120,0,121]⟩).isEmpty
#guard (Spelling.requirements 4 6 4 goal).isNone   -- spelling fits but its NUL does not
