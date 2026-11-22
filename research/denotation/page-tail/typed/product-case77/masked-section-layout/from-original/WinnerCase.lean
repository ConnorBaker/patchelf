import TypedWinner
open Patchelf Elf ClassView I386Image CLI PackageRpath.Publication
def main (args : List String) : IO Unit := do
  let [file,request,dest] := args | throw (IO.userError "input request output")
  let src ← IO.FS.readBinFile file
  let raw := request.toUTF8
  let cfg : Options := {forceRpath:=true,outputPath:=some ⟨dest⟩}
  let out ← IO.ofExcept (TypedPlaced.fromOriginal src raw cfg)
  let pe ← IO.ofExcept ((parse src).mapError reprStr)
  let a := forceArgs raw dest #[file]
  let some fallback := movedPublication? a cfg src pe.elf raw | throw (IO.userError "no candidate")
  let last ← IO.ofExcept fallback
  let picked ← Winner.selected a cfg src raw pe last
  commitPrepared a cfg ⟨file⟩ src picked
  IO.println s!"typed {out.val.size}, reached {picked.1.size}, retained final bytes {picked.1==out.val}"
