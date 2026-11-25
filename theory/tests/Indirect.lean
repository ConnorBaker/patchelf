import ElfTheory.Indirect

open ElfTheory.Indirect

/-- The gABI §4 example admits both an interior suffix and a separate copy. -/
private def pool := "\x00name.\x00Variable\x00able\x00xxx\x00".toUTF8
private def able := "able".toUTF8

#guard (List.range pool.size).filter (fun i => spelling pool i == some able) == [11, 16]
#guard choose? pool able == some 11
#guard choose? pool able (· != 11) == some 16
#guard choose? pool able (fun i => i != 11 && i != 16) == none

private def shifted := "\x00r\x00".toUTF8 ++ pool
#guard spelling pool 11 == spelling shifted 14
#guard spelling pool 11 != spelling shifted 11
#guard spelling pool 11 != spelling pool 14

#guard spelling pool 0 == some .empty
#guard symbolName pool 0 == some none
#guard symbolName pool 15 == some (some .empty)
#guard choose? pool .empty (· != 0) == some 6
#guard spelling .empty 0 == none
#guard symbolName .empty 0 == some none
#guard spelling "unterminated".toUTF8 0 == none
#guard choose? pool "ab\x00le".toUTF8 == none
#guard choose? ⟨#[0,255,0]⟩ ⟨#[255]⟩ == some 1
