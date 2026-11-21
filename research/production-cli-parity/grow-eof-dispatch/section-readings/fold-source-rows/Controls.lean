import Patchelf.Elf.LayoutEngine
open Patchelf.Elf Patchelf.Elf.Layout

/-- For every prefix length (including an oversized bound) the stateful
    layout cursor is determined by the prefix of original indexed rows.
    The accumulator and transform are completely arbitrary. -/
theorem prefixCursor (items : Array (Nat × Section)) (stop start : Nat)
    (original : Array Section) (keep : Nat → Section → Bool)
    (write : Section → Nat → Section) :
    (items.foldl (placeStep keep write) (original,start) 0 stop).2 =
      items.foldl (fun cursor (i,s) => if keep i s then cursor else
        roundUp cursor s.addralign.val + s.encodedSize) start 0 stop := by
  rw [Array.foldl_eq_foldl_extract, Array.foldl_eq_foldl_extract (f := fun (cursor : Nat) (x : Nat × Section) =>
    if keep x.1 x.2 then cursor else roundUp cursor x.2.addralign.val + x.2.encodedSize)]
  symm
  apply Array.foldl_hom Prod.snd (init := (original, start)) (g₁ := placeStep keep write)
  intro (out, cursor) (i, s)
  cases h : keep i s <;> simp [placeStep, h]

private def sec (content : SectionContent) (off align : Nat) : Section :=
  ⟨0,0,⟨0⟩,⟨off⟩,0,0,⟨align⟩,⟨0⟩,content⟩
private def blob (off align : Nat) (bs : ByteArray) : Section :=
  sec (.raw .SHT_PROGBITS rfl bs) off align
private def z := sec (.raw .SHT_NULL rfl {}) 99 8
private def bss := sec (.nobits 999) 777 32
private def one := blob 7 4 ⟨#[45]⟩
private def emptyAligned := blob 10 16 {}
private def original := #[z, one, one, emptyAligned, bss, blob 2 0 ⟨#[9]⟩]
private def readings (out : Array Section × Nat) :=
  (out.1.map (fun s => (s.offset.val,s.encodedSize)),out.2)
#guard readings (layoutSectionsFold original 3) ==
  (#[(99,0),(4,1),(8,1),(16,0),(777,0),(16,1)],17)

-- Changing the emitted section's size, type and offset cannot change how
-- much space the fold consumes for the input. The ordinary witness applies.
private def arbitrary (_ : Section) (_ : Nat) := bss
example (i : Nat) (hs : i < original.size)
    (ho : i < (placeFold layoutVerbatim arbitrary original 3).1.size) :
    (layoutVerbatim i original[i] = true ∧ (placeFold layoutVerbatim arbitrary original 3).1[i] = original[i]) ∨
    (layoutVerbatim i original[i] = false ∧ ∃ off, (placeFold layoutVerbatim arbitrary original 3).1[i] = arbitrary original[i] off) :=
  PlaceFold.placeFold_value_witness original 3 i hs ho
example : ¬ PlaceFold.TransformSpec arbitrary 0 := by
  intro h
  have := h.type_eq one 4
  contradiction
#guard readings (placeFold layoutVerbatim arbitrary original 3) ==
  (#[(99,0),(777,0),(777,0),(777,0),(777,0),(777,0)],17)

-- Keeping two distinct, nonempty original rows at exactly the same address
-- meets the value law and fails the actual geometric disjointness premise.
private def aliases := #[one, one]
private def keepAll (_ : Nat) (_ : Section) := true
example : ¬ PlaceFold.VerbatimWitness keepAll 100 aliases := by
  intro h
  have p := h.pair_disj 0 1 (by decide) (by decide) (by decide) rfl rfl
  exact (by decide : ¬ (_ ∨ _ ∨ _ ∨ _ ∨ _)) p
#guard readings (placeFold keepAll arbitrary aliases 9) == (#[(7,1),(7,1)],9)
#guard readings (layoutSectionsFold #[] 3) == (#[],3)

-- layoutVerbatim keeps ordinal zero even when its section is non-NULL.
-- Without the caller's section-zero premise, a fresh second row can overlap.
private def badZero := #[blob 4 4 ⟨#[45]⟩, blob 4 4 ⟨#[45]⟩]
#guard readings (layoutSectionsFold badZero 4) == (#[(4,1),(4,1)],5)
example : ¬ PlaceFold.PairDisjoint (layoutSectionsFold badZero 4) 0 1 := by
  intro h
  have p := h (by decide) (by decide)
  exact (by decide : ¬ (_ ∨ _ ∨ _ ∨ _ ∨ _)) p
