import Patchelf.CLI.Flags
open Patchelf.Elf Patchelf.CLI
def main (args : List String) : IO Unit := do
  let [input,out,path] := args | throw <| IO.userError "input out path"
  let bytes ← IO.FS.readBinFile input
  let src ← IO.ofExcept ((parse bytes).mapError parseErrorMessage)
  let result ← IO.ofExcept ((replacePathRowsBytes {} bytes src.elf path.toUTF8).mapError CliError.message)
  let .bytes dst := result | throw <| IO.userError "unexpected non-byte result"
  IO.FS.writeBinFile out dst
