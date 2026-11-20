import SourceCertificate
open Patchelf.Elf Patchelf.CLI
def main (args : List String) : IO Unit := do
  let [src,run,r] := args | throw (IO.userError "expected 3 paths")
  let b ← IO.FS.readBinFile src
  let .ok parsed := parse b | throw (IO.userError "parse")
  for (mode,name) in [(false,run),(true,r)] do
    let .ok (.bytes out) := replacePathRowsBytes {forceRpath := mode} b parsed.elf ⟨#[255]⟩ | throw (IO.userError "pure")
    IO.FS.writeBinFile name out
