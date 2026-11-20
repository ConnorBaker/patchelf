import SlotName
open Patchelf.Elf Patchelf.Research.FreshPath

private def checkCase (label : String) (pool text : ByteArray) (index : Nat) (want : Bool) : IO Unit := do
  let some name := (StringTable.mk pool).lookup index | throw (IO.userError "unterminated original")
  let kept := decide (NameAgreement pool text 1 7 index name)
  let actual := (StringTable.mk (rewritePathRange pool 1 7 text)).lookup index
  unless kept == want && (actual == some name) == want do throw (IO.userError label)
  IO.println s!"{label}: original={repr name.data} qualified={kept} reopened={repr (actual.map (·.data))}"

def main : IO Unit := do
  let pool : ByteArray := ⟨#[0,112,114,101,86,95,49,0,78,0]⟩
  checkCase "separate name" pool "altV_1".toUTF8 8 true
  checkCase "equal suffix" pool "altV_1".toUTF8 4 true
  checkCase "changed suffix" pool "altV_2".toUTF8 4 false
  checkCase "old terminator" pool "altV_1".toUTF8 7 true
  checkCase "new NUL on first byte" pool "abc".toUTF8 4 false
