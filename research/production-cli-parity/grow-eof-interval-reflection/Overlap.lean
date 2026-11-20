import Patchelf.Elf.GrowEOF
open Patchelf.Elf Patchelf.Elf.Layout
private def raw (off size : Nat) : Section :=
  ⟨0,6,⟨4096+off⟩,⟨off⟩,0,0,⟨1⟩,⟨0⟩,.raw ShType.SHT_PROGBITS (by decide) (ByteArray.mk (Array.replicate size 0))⟩
-- Touching endpoints are disjoint; a one-byte overlap is retained as overlap.
example : rangeOverlapsSection 0 100 (raw 100 16) = false := rfl
example : rangeOverlapsSection 0 101 (raw 100 16) = true := rfl
example : rangeOverlapsSection 116 120 (raw 100 16) = false := rfl
example : rangeOverlapsSection 115 120 (raw 100 16) = true := rfl
-- This positional predicate is stronger than set disjointness for empties.
example : rangeOverlapsSection 105 105 (raw 100 16) = true := rfl
example : rangeOverlapsSection 100 116 (raw 105 0) = true := rfl
example : rangeOverlapsSection 100 100 (raw 100 0) = false := rfl
example : rangeOverlapsSection 100 116 {raw 105 0 with content := .nobits 4096} = false := rfl
-- The existing theorem still recovers its original concrete interval relation.
example : IntervalDisjoint 0 100 100 116 :=
  (rangeOverlapsSection_false_disjoint 0 100 (raw 100 16) rfl).resolve_left
    (by decide) |>.resolve_left (by decide)
