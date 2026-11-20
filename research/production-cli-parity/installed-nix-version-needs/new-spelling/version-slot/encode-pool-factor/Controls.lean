import Bridge
open Patchelf.Elf.Encoder Patchelf.Elf
-- Disjoint writes commute; the bounded law deliberately excludes this conflict.
#guard splice (splice ⟨#[1,2,3,4]⟩ 1 ⟨#[9]⟩) 1 ⟨#[8]⟩ !=
  splice (splice ⟨#[1,2,3,4]⟩ 1 ⟨#[8]⟩) 1 ⟨#[9]⟩
-- Equal-byte overlaps can commute: separation is a sufficient profile.
#guard splice (splice ⟨#[1,2,3,4]⟩ 1 ⟨#[9]⟩) 1 ⟨#[9]⟩ ==
  splice (splice ⟨#[1,2,3,4]⟩ 1 ⟨#[9]⟩) 1 ⟨#[9]⟩
-- An unbounded splice is a no-op, rather than a truncating copy.
#guard splice ⟨#[1,2,3,4]⟩ 4 ⟨#[9]⟩ == ⟨#[1,2,3,4]⟩
#guard StoredNeeded.emit ⟨#[1,2,3,4]⟩ [(⟨3,2⟩,⟨#[8,9]⟩)] == ⟨#[1,2,3,8]⟩
-- Bounds are necessary when identifying splice with the actual partial-copy emitter.
#guard splice ⟨#[1,2,3,4]⟩ 3 ⟨#[8,9]⟩ !=
  StoredNeeded.emit ⟨#[1,2,3,4]⟩ [(⟨3,2⟩,⟨#[8,9]⟩)]
