import Patchelf.Elf.MixedPathSpelling
open Patchelf.Elf ClassView StoredNeeded NeededReplacement
def main : IO Unit := do
  let src := ByteArray.mk #[0,0,0,0,0,0,0,0]
  let path := "a".toUTF8
  let goal := "K".toUTF8
  let window : Span := ⟨0,4⟩
  let other : Span := ⟨4,4⟩
  let cell : Span := ⟨1,1⟩
  let endCell : Span := ⟨8,1⟩
  let ws : Words := [(cell,goal),(⟨4,2⟩,path.push 0)]
  let target := emit src ws
  unless decide (Licensed src ws []) &&
      (StringTable.mk (window.bytes target)).lookup 1 == some goal &&
      maySpell src path goal window cell endCell &&
      !maySpell src path goal other cell endCell &&
      (window.bytes src == other.bytes src) do
    throw (IO.userError "equal-byte origins must distinguish actual scalar writes")
  IO.println "same bytes at different physical origins; field-supplied K admitted at owner"
