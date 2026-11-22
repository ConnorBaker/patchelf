import OriginalCover
open Patchelf Elf ClassView CLI PackageRpath.Publication
def main (argv : List String) : IO Unit := do
  let [file,dest,expected] := argv | throw (IO.userError "SRC DEST accepted|source|coverage")
  let src ← IO.FS.readBinFile file
  let raw := "$ORIGIN/../lib".toUTF8
  let pe ← IO.ofExcept ((parse src).mapError parseErrorMessage)
  let a := forceArgs raw dest #[file]
  let cfg : Options := {forceRpath:=true,outputPath:=some ⟨dest⟩}
  let parts := FileTrailer.split src pe.elf
  let holes := parts.holes.filter (FileTrailer.hasData src)
  let proof := Winner.covered src raw
  match proof with
  | .error err =>
    unless (expected=="source" && err=="fresh counted pool needs vacant source-zero gap") ||
      (expected=="coverage" && err=="outside original single-hole coverage") do throw (IO.userError err)
    IO.println s!"source refusal holes={holes.size} {err}"
  | .ok r =>
    unless expected=="accepted" do throw (IO.userError "unexpected original applicability")
    let winner ← Winner.selected a cfg src raw pe (r.val.move.clean,some r.val.move.clean)
    let proposal ← preferredPathOutput a cfg src
    let gate := pathOrNeededBytes a cfg src proposal
    flagFile a cfg ⟨file⟩
    let issued ← IO.FS.readBinFile dest
    unless issued==winner.1 && winner.2==some issued && (validateBytes issued).isOk do
      throw (IO.userError "destination, warning or validation mismatch")
    IO.println s!"original qualified holes={holes.size}, preferred prepared={gate.isOk}, matched preferred={issued==proposal}, matched pool={issued==r.val.move.clean}, bytes={issued.size}"
