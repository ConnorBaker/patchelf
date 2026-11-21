import Fit
open Patchelf.Elf ClassView StoredNeeded
def main (args : List String) : IO Unit := do
  let [path,wanted,start,len] := args | throw <| IO.userError "file, wanted, start, length"
  let src ← IO.FS.readBinFile path
  let name : Span := ⟨start.toNat!,len.toNat!⟩
  match PackageRpath.Fitting.construct src wanted.toUTF8 [name] with
  | .error e => IO.println e
  | .ok out => IO.println s!"ok {name.bytes src == name.bytes out.val}"
