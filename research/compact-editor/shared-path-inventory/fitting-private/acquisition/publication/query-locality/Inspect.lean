import Local
import Batteries.Tactic.OpenPrivate
open Editor Editor.Header Editor.Dynamic Acquisition
open private Image Image.strtab Image.objectValues Image.dynamicObjects geometryQuery image from Editor.Dynamic
def check (src out : ByteArray) : Except String String := do
  let dir ← readDirectory src
  let v ← image src
  let fresh ← image out
  let a := (Image.strtab v).file
  let q := (Image.objectValues v).run
  let sl := q.spans src
  let geo := (geometryQuery dir).run.spans src
  let observed := (← Image.dynamicObjects v src)
  let other := (← Image.dynamicObjects fresh out)
  let agrees := fun (spans : List Area) => spans.all fun s => s.bytes src == s.bytes out
  return s!"geometry agrees {agrees geo}; object spans {sl.length}; linked pool {sl.contains a}; object spans agree {agrees sl}; complete object values {observed == other}; returned {observed.length}; disagreed {repr ((sl.filter (fun s => s.bytes src != s.bytes out)).map fun t => (t.pos,t.len))}"
def main (args : List String) : IO Unit := do
  let [source,after] := args | throw <| IO.userError "source output"
  IO.println (← IO.ofExcept <| check (← IO.FS.readBinFile source) (← IO.FS.readBinFile after))
