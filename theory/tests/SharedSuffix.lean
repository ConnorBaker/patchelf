import ElfTheory.NeededPool
open ElfTheory NeededPool

private def original := ByteArray.mk (#[1] ++ Array.replicate 15 0) ++ "abc\x00bc\x00".toUTF8
private def layout : Layout := {pool := ⟨16,7⟩, slots := [0,8], frame := []}
private def target (s : ByteArray) := if s == "abc".toUTF8 then "axc".toUTF8 else s
private def edit (keep : List Nat) :=
  realize? original layout [(0,8),(8,8)] target ⟨0,4⟩ keep

-- The unchanged first reader initially sees the suffix "bc" at index 1.
-- The second word is held at zero, so changing "abc" to "axc" overwrites it.
-- The first reader must abandon its preferred index and use the second "bc".
#guard (edit [8]).map (fun out => (out[0]!,out[8]!,layout.pool.bytes out)) ==
  some (4,0,"axc\x00bc\x00".toUTF8)
#guard (edit [0,8]).isNone
