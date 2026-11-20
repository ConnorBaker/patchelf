import BackingChoice
open Patchelf.Research.BackingChoice
def main (args : List String) : IO Unit := do
  let [page,file,dest] := args | throw (IO.userError "expected page, input and output")
  let some n := page.toNat? | throw (IO.userError "invalid page")
  let src ← IO.FS.readBinFile file
  let p ← IO.ofExcept (placement src n)
  let dst ← IO.ofExcept (remove src n)
  IO.FS.writeBinFile dest dst
  IO.println s!"{n}\t{src.size}\t{p.base}\t{p.width}\t{p.fresh}\t{p.dynamic.pos}\t{dst.size}\t{p.kept.length}"
