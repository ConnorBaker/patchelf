import Patchelf.Elf.PathVersionNeeds
open Patchelf.Elf Patchelf.Elf.ClassView
private def text (d : PathVersionNeeds.Demand) :=
  (d.1.data.toList,d.2.2.map (fun a => a.2.2.2.data.toList))
def main (args : List String) : IO Unit := do
  for name in args do
    let bs ← IO.FS.readBinFile name
    let some s ← IO.ofExcept (pathNameSource bs) | throw (IO.userError "missing")
    let demands ← IO.ofExcept (PathVersionNeeds.atSource bs s)
    let linked := demands.1.map (List.map text)
    let runtime := demands.2.map fun w => (w.1,w.2.map fun rs => rs.map text)
    IO.println (repr (linked,runtime))
