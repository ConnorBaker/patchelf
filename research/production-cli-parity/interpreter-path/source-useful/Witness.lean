import Rebind
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.ClassView.InterpUseful
def main (args : List String) : IO Unit := do
  let [file,operand,expected] := args | throw <| IO.userError "source, raw operand, expected outcome"
  let src ← IO.FS.readBinFile file
  let path ← IO.FS.readBinFile operand
  match checkExact src path with
  | .error e =>
    unless expected == e do throw <| IO.userError s!"unexpected refusal {e}"
    IO.println s!"refused {e}"
  | .ok q =>
    let _ := exact_useful q.exactSource
    let some out ← IO.ofExcept (q.v.rebindInterpreter? src path) | throw <| IO.userError "no edit"
    let v ← IO.ofExcept (view out)
    let c ← IO.ofExcept (v.interpreter out)
    let k ← IO.ofExcept (v.kernelInterpreter out)
    unless c == InterpSection.visible path && k == c do throw <| IO.userError "incorrect path"
    unless expected == "accept" do throw <| IO.userError "unexpected success"
    IO.println s!"admitted at {q.s.file.pos}, section/program extent {q.s.file.len}, visible bytes {k.data}"
