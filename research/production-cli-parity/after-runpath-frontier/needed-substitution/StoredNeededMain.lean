import StoredNeeded
open Patchelf.Research.StoredNeeded

private def pairs : List String → Except String (List Names)
  | [] => .ok []
  | a::b::rest => ((a.toUTF8,b.toUTF8) :: ·) <$> pairs rest
  | _ => .error "expected an even number of replacement arguments"

def main (args : List String) : IO Unit := do
  let input::output::opts := args | throw (IO.userError "INPUT OUTPUT [OLD NEW]...")
  let source ← IO.FS.readBinFile input
  let target ← IO.ofExcept (set source (← IO.ofExcept (pairs opts)))
  IO.FS.writeBinFile output target.val
