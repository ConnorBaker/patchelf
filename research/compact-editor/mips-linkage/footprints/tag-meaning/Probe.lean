import Editor.Dynamic
import Batteries.Tactic.OpenPrivate
open Editor Header Dynamic
open private image Image Image.ss Image.ps sourcePages Image.relativeReferent Image.relocationQuery Image.relocationReads Image.operands from Editor.Dynamic
private def showSpans (ranges : List Area) := toString (ranges.map fun a => (a.pos,a.len))
private def inspect (file : String) : IO Unit := do
  let src ← IO.FS.readBinFile file
  let .ok v := image src | do IO.println s!"{file}\timage declined"; return
  let some sym := (Image.ss v).toList.find? (·.kind == 11) | do IO.println s!"{file}\tno symbol table"; return
  let worlds := sourcePages (Image.ps v) none
  let count := sym.file.len/(format src).pick 16 24
  for keep in [false,true] do
    let q := (Image.relocationQuery v (src.extract 0 64) count keep (if keep then worlds else []) (Image.relativeReferent v worlds)).run
    let result := match q.run src with
      | .error e => e
      | .ok m => showSpans m.ranges ++ "\t" ++ showSpans m.destinations
    IO.println s!"{file}\t{keep}\t{showSpans (q.spans src)}\t{result}"
  let abi := match Image.operands v src with | .ok xs => s!"ok {xs.length}" | .error e => e
  let memory := match Image.relocationReads v src worlds true [] with
    | .ok m => showSpans m.ranges ++ "\t" ++ showSpans m.destinations | .error e => e
  IO.println s!"{file}\tpublic\t{abi}\t{memory}"
def main (args : List String) := args.forM inspect
