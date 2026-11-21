import Patchelf.Elf.PathVersionPlacement
open Patchelf Elf ClassView MappedPathSet
def main (args : List String) : IO Unit := do
  let input ← IO.FS.readBinFile args[0]!
  let some s ← IO.ofExcept (pathNameSource input) | throw (IO.userError "no source")
  let held ← IO.ofExcept (initialObjectsAt input {s with worlds:=[]})
  let (.some (page,role::_)) := s.worlds.head? | throw (IO.userError "no mapped role")
  let broken := {s with worlds:=[(page,[{role with layers:=[]}])]}
  let actual := do retainObjectValues input input held (← initialObjectsAt input broken)
  match actual with
  | .ok _ => throw (IO.userError "lost enrollment failure")
  | .error e =>
    unless e != "initial object data changed" do throw (IO.userError "compared before acquiring")
    IO.println s!"unpaired role acquisition: {e}"
  let val := objectValues s.view input [] [⟨0,1,none,⟨0,1⟩⟩]
  unless !val.isOk do throw (IO.userError "hole disappeared behind missing counterpart")
