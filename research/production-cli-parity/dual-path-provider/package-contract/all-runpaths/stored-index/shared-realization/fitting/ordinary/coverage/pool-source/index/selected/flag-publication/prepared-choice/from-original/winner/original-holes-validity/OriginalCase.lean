import ClassNormal
import ClassDecision
open Patchelf Elf ClassView CLI Moved.Publication PackageRpath.Publication

def main (args : List String) : IO Unit := do
  let [file,request,dest] := args | throw (IO.userError "SOURCE REQUEST SCRATCH_OUTPUT")
  let src ← IO.FS.readBinFile file
  let raw := request.toUTF8
  let pe ← IO.ofExcept ((parse src).mapError parseErrorMessage)
  let parts := FileTrailer.split src pe.elf
  let populated := parts.holes.filter (FileTrailer.hasData src)
  let cfg : Options := {forceRpath := true, outputPath := some ⟨dest⟩}
  let a := forceArgs raw dest #[file]
  let stored := storedMode? src raw pe.elf true
  let restored ← stored.mapM (restorePathOutput a cfg src pe.elf parts)
  let result := normal src raw
  IO.println s!"original holes={parts.holes.size} populated={populated.size} source-witness={result.isOk} stored={stored.isSome} storedRestored={restored==stored}"
  if let .ok r := result then
    let pair ← Winner.selected a cfg src raw pe (r.val.move.clean,some r.val.move.clean)
    IO.FS.writeBinFile dest pair.1
    IO.println s!"selected size={pair.1.size} changed={pair.1 != src} valid={(validateBytes pair.1).isOk} equals-pool={pair.1 == r.val.move.clean}"
