import Patchelf.Elf.ClassPathSlot
open Patchelf.Elf.ClassView

def main (args : List String) : IO Unit := do
  let [oldFile, newFile] := args | throw <| IO.userError "expected original and edited files"
  let original ← IO.ofExcept (osPathPayloads (← IO.FS.readBinFile oldFile))
  let emitted ← IO.ofExcept (osPathPayloads (← IO.FS.readBinFile newFile))
  unless original == emitted do throw <| IO.userError "OS program payload changed"
