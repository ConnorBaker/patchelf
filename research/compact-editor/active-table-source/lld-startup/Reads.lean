import Editor.Dynamic
import Batteries.Tactic.OpenPrivate
open Editor Editor.Header Editor.Dynamic
open private Image image Image.dynamic Image.ps Image.ss Image.metadata Image.placementReads
  sourcePages finalWriteAccess beforeLoad from Editor.Dynamic

def resources (src : ByteArray) : Except String (List Nat × Bool × Bool × Bool × Except String Unit) := do
  let v ← image src
  let d := Image.dynamic v
  let ps := Image.ps v
  let ss := Image.ss v
  let pages := sourcePages ps none
  let a : Area := ⟨d.va, d.file.len⟩
  let body := d.file.bytes src ++ ⟨Array.replicate (2*(format src).width) 0⟩
  let (support, observed) ← Image.placementReads v src
  let spans := observed ++ (ss.toList.filter (·.kind != 8)).map (·.file)
  return (pages, finalWriteAccess ps pages d.file.pos a true,
    finalWriteAccess ps pages d.file.pos a false,
    (beforeLoad v src body spans pages).isSome,
    (freshPlace src body ps ss (Image.metadata v) support spans d.alignment none none true).map fun _ => ())

def main (args : List String) : IO Unit := do
  for file in args do
    IO.println (repr (resources (← IO.FS.readBinFile file)))
