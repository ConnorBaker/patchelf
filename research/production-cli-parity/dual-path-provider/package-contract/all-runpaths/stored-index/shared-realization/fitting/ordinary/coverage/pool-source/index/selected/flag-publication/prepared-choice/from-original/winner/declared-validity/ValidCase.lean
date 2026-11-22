import PublicWinner
open Patchelf Elf ClassView CLI MappedPathSet Moved.Publication PackageRpath.Publication
def main (args : List String) : IO Unit := do
  let [f,dest] := args | throw (IO.userError "SOURCE DEST")
  let src ← IO.FS.readBinFile f
  let raw := "$ORIGIN/../lib".toUTF8
  let r ← IO.ofExcept (Winner.fromOriginal src raw)
  let pe ← IO.ofExcept ((parse src).mapError parseErrorMessage)
  let a := forceArgs raw dest #[f]
  let opts : Options := {forceRpath:=true,outputPath:=some ⟨dest⟩}
  let pair ← Winner.selected a opts src pe (r.val.move.clean,some r.val.move.clean)
  IO.ofExcept ((validateBytes pair.1).mapError (·.message))
  unless pair.2 == some pair.1 do throw (IO.userError "unexpected warning subject")
  flagFile a opts ⟨f⟩
  unless (← IO.FS.readBinFile dest)==pair.1 do throw (IO.userError "wrong file published")
  IO.println s!"source-certified, size {pair.1.size}, moved {pair.1 == r.val.move.clean}, declared valid, exact destination and warning subject"
