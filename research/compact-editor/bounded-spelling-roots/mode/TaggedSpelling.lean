import ElfTheory.Spelling

/-! Exact joint readings at supplied ELF64 little-endian row and pool coordinates.
    The ordinary fitting caller independently elects several bounded pools and excludes
    overlapping DYNAMIC storage. Its source theorem has additional obligations. -/
namespace TaggedSpelling
open ElfTheory Spelling Coordinates Dependent

private def wordChoices (word width value : Nat) : Alternatives Nat UInt8 :=
  if value < 256^width then [Word.requestAt word value width] else []

private theorem models_word : Models (wordChoices word width value) file ↔ Word.valueAt file word width = value := by
  have bound := Word.valueAt_lt file word width
  by_cases h : value < 256^width
  · simp [wordChoices,h,Models,Word.requestAt_iff _ _ _ _ h]
  · simp [wordChoices,h,Models]; omega

/-- One elected offset for a tag and indexed spelling. Other readings can share any coordinate. -/
def taggedAt (tagPos word width pos len tag i : Nat) (name : ByteArray) (retain : Alternatives Nat UInt8) :=
  both (wordChoices tagPos width tag) (both (wordChoices word width i)
    (both ((atInverse pos len i).compile name) retain))

theorem models_taggedAt :
    Models (taggedAt tagPos word width pos len tag i name retain) file ↔
      Word.valueAt file tagPos width = tag ∧ Word.valueAt file word width = i ∧
      atIndex pos len i file = some name ∧ Models retain file := by
  simp only [taggedAt,models_both,models_word,(atInverse ..).exact_iff]

/-- The complete inverse when the row may select any offset in its bounded pool. -/
def tagged (tagPos word width pos len tag : Nat) (name : ByteArray) (retain : Alternatives Nat UInt8) :=
  both (wordChoices tagPos width tag) (both ((inverseAt word width pos len).compile name) retain)

theorem models_tagged :
    Models (tagged tagPos word width pos len tag name retain) file ↔
      Word.valueAt file tagPos width = tag ∧ readAt word width pos len file = some name ∧ Models retain file := by
  simp only [tagged,models_both,models_word,(inverseAt ..).exact_iff]

private def goal := "xy".toUTF8

-- The bounded pool starts inside an ELF64 tag and crosses its operand.
-- An old RPATH tag (15) reads "a" at offset 12. Retain that string at its
-- original address while installing a RUNPATH (29) with spelling "xy".
private def before (i : Nat) : UInt8 :=
  if i = 0 then 15 else if i = 8 then 12 else if i = 16 then 97 else if i = 20 then 88 else 0
private def retain (cs : List Nat) : Alternatives Nat UInt8 :=
  [cs.map fun i => (.inl i,before i)]
private def pathEdit (cs : List Nat) :=
  Dependent.solve? (tagged 0 8 8 4 17 29 goal (retain cs)) before

#guard (Word.valueAt before 0 8,Spelling.readAt 8 8 4 17 before) == (15,some "a".toUTF8)
#guard (pathEdit [16,17]).map (fun f =>
    (Word.valueAt f 0 8,Word.valueAt f 8 8,Spelling.readAt 8 8 4 17 f,f 16,f 17)) ==
    some (29,14,some goal,97,0)
-- Retaining the final byte denies the only remaining NUL. Either request
-- can still be satisfied individually on precisely those retained bytes.
#guard (pathEdit [16,17,20]).isNone
#guard (Dependent.solve? (both ((Spelling.inverseAt 8 8 4 17).compile goal)
    (retain [16,17,20])) before).isSome
#guard (Coordinates.solve? (Word.requestAt 0 29 8 ++ (retain [16,17,20]).flatten) before).isSome

private def result (i : Nat) : UInt8 :=
  if i = 0 then 29 else if i = 8 then 14 else if i = 16 then 97 else
    if i = 18 then 120 else if i = 19 then 121 else 0

-- Prove the shared-coordinate model using the bounded reader's inverse law.
example : Models (taggedAt 0 8 8 4 17 29 14 ⟨#[120,121]⟩ (retain [16,17])) result := by
  apply models_taggedAt.mpr
  refine ⟨by decide,by decide,(Spelling.at_iff ..).mpr ?_,?_⟩
  · unfold Spelling.requirements
    simp [ByteArray.size]
    change Satisfies [(.inl 18,120),(.inl 19,121),(.inl 20,0)] result
    simp [Satisfies,List.mem_cons,forall_eq_or_imp,Probe.read,result]
  · change Models [[(.inl 16,97),(.inl 17,0)]] result
    refine ⟨_,.head _,?_⟩
    simp [Satisfies,List.mem_cons,forall_eq_or_imp,Probe.read,result]

example : Dependent.solve? (taggedAt 0 8 8 4 17 29 0 goal (retain [16,17])) before = none := by
  rw [Dependent.solve?_eq_none_iff]
  rintro ⟨file,h⟩
  have ⟨tag,_,reads,_⟩ := models_taggedAt.mp h
  have tagBytes := (Word.requestAt_iff file 0 29 8 (by decide)).2 tag
  obtain ⟨q,hq,spell⟩ := (Spelling.at_iff ..).mp reads
  -- Pool offset zero begins at file byte 4, inside the eight-byte tag.
  have zero := tagBytes (.inl 4,0) (by decide)
  have x := spell (.inl 4,120) (by
    unfold Spelling.requirements at hq
    split at hq <;> simp_all
    subst q
    decide)
  exact (by decide : (0:UInt8) ≠ 120) (zero.symm.trans x)

end TaggedSpelling
