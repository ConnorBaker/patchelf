import StoredPair
open Patchelf.CLI.ForeignPair
def main (args : List String) : IO UInt32 := do
  let [src,path,name] := args | return 2
  match qualify (← IO.FS.readBinFile src) path.toUTF8 name.toUTF8 true with
  | .error why => IO.println why; return 1
  | .ok _ => return 0
