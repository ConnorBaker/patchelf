import CanonicalSource
import OldQualify
open Patchelf Patchelf.Elf Patchelf.CLI OriginalComparison

def main (args : List String) : IO Unit := do
  let [input] := args | throw (IO.userError "INPUT")
  let src ← IO.FS.readBinFile input
  let parsed ← IO.ofExcept ((parse src).mapError reprStr)
  let plan ← IO.ofExcept (qualify {forceRpath:=true} src "$ORIGIN/providers".toUTF8 parsed.elf)
  let some di := parsed.elf.dynamicIdx | throw (IO.userError "DYNAMIC")
  let broken := plan.words ++ [(ClassView.Span.mk (plan.st.offset.val+120) 1,ByteArray.mk #[120])]
  let result := ModeImage.qualifyCanonical src broken parsed.elf.header di plan.poolIdx
    plan.row.value.toNat plan.slot.span.len plan.slot.stop "$ORIGIN/providers".toUTF8 true
  IO.println (repr (match result with | .ok _ => "accepted" | .error e => e))
