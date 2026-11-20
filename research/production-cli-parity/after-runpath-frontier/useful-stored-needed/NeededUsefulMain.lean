import NeededUseful
open Patchelf.Research.UsefulStoredNeeded Patchelf.Research.StoredNeeded

private def options : List String → Except String (List Names)
  | [] => .ok []
  | a::b::rest => ((a.toUTF8,b.toUTF8)::·) <$> options rest
  | _ => .error "expected an even number of replacement arguments"

def main : List String → IO Unit
  | ["read",input] => do
    let values ← IO.ofExcept (Patchelf.Research.UsefulStoredNeeded.observe (← IO.FS.readBinFile input))
    IO.println (repr (values.map fun (role,(rt,linked)) => (role,rt.data.toList,linked.data.toList)))
  | "set"::input::output::opts => do
    let dst ← IO.ofExcept (Patchelf.Research.UsefulStoredNeeded.set (← IO.FS.readBinFile input) (← IO.ofExcept (options opts)))
    IO.FS.writeBinFile output dst.val
  | _ => throw (IO.userError "read FILE | set INPUT OUTPUT [OLD NEW]...")
