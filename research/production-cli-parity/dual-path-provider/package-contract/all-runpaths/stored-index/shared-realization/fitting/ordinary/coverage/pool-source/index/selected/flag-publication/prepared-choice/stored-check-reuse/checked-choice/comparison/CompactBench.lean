import Compact
open Patchelf Elf CLI
def main (args : List String) : IO Unit := do
  let [file,request,expected] := args | throw (IO.userError "source request expected")
  let data ← IO.FS.readBinFile file
  let pe ← IO.ofExcept ((parse data).mapError reprStr)
  let start ← IO.monoMsNow
  let some bytes := StoredCompact.storedMode data request.toUTF8 pe.elf true | throw (IO.userError "no bytes")
  let elapsed := (← IO.monoMsNow)-start
  unless bytes == (← IO.FS.readBinFile expected) do throw (IO.userError "unexpected bytes")
  IO.println s!"{elapsed}"
