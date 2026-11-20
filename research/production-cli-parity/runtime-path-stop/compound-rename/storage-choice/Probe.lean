import Patchelf.CLI.RenameNames
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.CLI

def showNames (m : PathSymbolNames) :=
  (m.1.map (·.map (fun (x : Option ByteArray) => x.bind String.fromUTF8?)), m.2.map fun (p,rs) =>
    (p, rs.map fun (r : DeclaredSymbolNames) => r.map fun (ns : Array (Option ByteArray)) => ns.map (fun (x : Option ByteArray) => x.bind String.fromUTF8?)))

def main (args : List String) : IO Unit := do
  for path in args do
    let src ← IO.FS.readBinFile path
    let parsed ← IO.ofExcept (parse src |>.mapError (fun e => reprStr e))
    let some after ← IO.ofExcept (renamedSymbols parsed.elf [("stub","swap")] |>.mapError (fun _ => "rename failed")) | throw (IO.userError "no change")
    let some source ← IO.ofExcept (pathSymbolNames src) | throw (IO.userError "missing source")
    let some target ← IO.ofExcept (renameNamesGoal src parsed.elf after) | throw (IO.userError "missing goal")
    IO.println (reprStr (showNames source))
    IO.println (reprStr (showNames target))
