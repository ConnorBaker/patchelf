import Patchelf.CLI.Flags
open Patchelf.Elf Patchelf.Elf.ClassView
def test (src out ip : ByteArray) : Except String String := do
  checkInterpreterNames src out ip
  let v ← view out
  let s := (← v.section out ".interp").file
  let some p := v.segments.find? (·.kind == 3) | throw "missing PT_INTERP"
  return s!"public=true; sameSpan={p.file == s}; exactCountedSection={s.bytes out == ip.push 0}"
def main (args : List String) : IO Unit := do
  let [source, target, want] := args | throw (IO.userError "expected original, result, interpreter")
  IO.println (← IO.ofExcept (test (← IO.FS.readBinFile source) (← IO.FS.readBinFile target) want.toUTF8))
