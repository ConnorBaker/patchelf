import FiniteEdge
open Patchelf.Elf Patchelf.Elf.ResolutionCache
def main (args : List String) : IO Unit := do
  let idx :: names := args | throw (IO.userError "row and input filenames required")
  let some i := idx.toNat? | throw (IO.userError "numeric original row required")
  for name in names do
    let input ← IO.FS.readBinFile name
    let .ok pe := parse input | throw (IO.userError "malformed input")
    match acquire input pe.elf i with
    | .error msg => IO.println s!"{name}: {msg}"
    | .ok q => IO.println s!"{name}: section {q.owner}->{q.dest}, sh_info {q.target}->{q.compact}"
