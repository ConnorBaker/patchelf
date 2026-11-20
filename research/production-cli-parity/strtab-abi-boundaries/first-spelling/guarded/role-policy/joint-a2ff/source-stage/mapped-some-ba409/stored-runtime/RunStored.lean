import Stored
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.ClassView.MappedPathSet RealStored
def main (args : List String) : IO Unit := do
  let [name,wanted] := args | throw (IO.userError "file and path")
  let b ← IO.FS.readBinFile name
  let text := wanted.toUTF8
  let some s ← IO.ofExcept (pathNameSource b) | throw (IO.userError "unacquired")
  let actual := stored b s 29 text
  let msg {α : Type} (x : Except String α) := match x with | .error e => e | .ok _ => "yes"
  let reads := do let out ← actual; let _ ← check b s text false out; return out != b
  IO.println s!"{name} wanted={wanted} source={msg (qualifies b text false)} actual={msg actual} acquired={repr reads}"
