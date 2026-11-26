import ElfTheory.PoolExtension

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

private def short := "\x00a".toUTF8.push 0
private def long := short.push 0
#guard appendCommon? short long able == some (long ++ able.push 0, long.size)
#guard appendCommon? long short able == appendCommon? short long able
#guard (commonPrefix? short ("\x00b".toUTF8.push 0)).isNone
-- Extension preserves successful old indices. An out-of-range index can become valid.
#guard spelling short short.size == none && spelling long short.size == some .empty
-- The necessity direction needs a terminal NUL: neither suffix here supplies a reading.
#guard (commonPrefix? (short.push 98) (short.push 99)).isNone
#guard (List.range (short.size+1)).all (fun i => spelling (short.push 98) i == spelling (short.push 99) i)
