import Patchelf.CLI.Flags

open Patchelf.Elf Patchelf.CLI

def main (args : List String) : IO Unit := do
  let [source, dest, oldAddr, newAddr, forced, operand] := args | throw <| IO.userError "source, destination, old byte address, new PT_INTERP address, mask"
  let some off := oldAddr.toNat? | throw <| IO.userError "invalid offset"
  let some atNew := newAddr.toNat? | throw <| IO.userError "invalid new address"
  let src ← IO.FS.readBinFile source
  let final ← IO.FS.readBinFile dest
  let pe ← IO.ofExcept <| (parse src).mapError reprStr
  let opts : Options := {pageSize := some 16}
  let request := operand.toUTF8
  let body := FileTrailer.split src pe.elf
  let move := (interpreterMove body.body pe.elf request).isSome
  unless move == (forced == "yes") do throw <| IO.userError "different source move decision"
  let raw ← IO.ofExcept <| (interpreterBytes opts body.body pe.elf request).mapError CliError.message
  let revised ← IO.ofExcept <| ((ProgramEditSource.ofInput body.body pe).step raw (setInterp := some request)).mapError CliError.message
  let result ← IO.ofExcept (FileTrailer.restore src pe.elf body revised.bytes)
  unless final == result do throw <| IO.userError "ordinary command and actual typed setter differ"
  let v ← IO.ofExcept (ClassView.view final)
  let kernelPath ← IO.ofExcept (v.kernelInterpreter final)
  let named ← IO.ofExcept (v.interpreter final)
  let some p := v.segments.find? (·.kind == 3) | throw <| IO.userError "missing output interpreter"
  unless p.file.pos == atNew && kernelPath == request && named == request && src[off]? == final[off]? do
    throw <| IO.userError "wrong emitted payload or location"
  unless (validateBytes final).isOk do throw <| IO.userError "native verifier refused"
  IO.println s!"move={move}, PT_INTERP={p.file.pos}, retained {off}: {repr src[off]?} → {repr raw[off]?} → {repr final[off]?}, size={final.size}"
