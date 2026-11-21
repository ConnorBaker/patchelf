import MappedCounted
open Patchelf Elf ClassView Fields Fields.Columns Patchelf.Research.Growth
def main (args : List String) : IO Unit := do
  let [file,mode] := args | throw (IO.userError "published file and request")
  let raw := if mode=="normal" then "/nonexistent:$ORIGIN/libs".toUTF8 else "$ORIGIN/libs".toUTF8.push 0++mode.toUTF8
  let bytes ← IO.FS.readBinFile file
  let actual ← IO.ofExcept (countedWorlds bytes raw.size)
  unless actual==roster.map (fun (size,k) => (size,List.replicate k #[raw.push 0])) do
    throw (IO.userError "mapped counted path differs")
  IO.println (mode,actual.map fun (size,roots) => (size,roots.length))
