import ClassNormal
import ClassDecision
open Patchelf Elf ClassView CLI Moved.Publication PackageRpath.Publication
def main (args : List String) : IO Unit := do
  let [file,off,trail] := args | throw (IO.userError "SOURCE OFFSET TRAILER?")
  let raw := "$ORIGIN/../lib".toUTF8
  let src ← IO.FS.readBinFile file
  let src := src.set! off.toNat! 171
  let src := if trail == "1" then src++"example-payload-trailer".toUTF8 else src
  let pe ← IO.ofExcept ((parse src).mapError parseErrorMessage)
  let p := FileTrailer.split src pe.elf
  let a := forceArgs raw "" #[file]
  let o : Options := {forceRpath:=true}
  let stored := storedMode? src raw pe.elf true
  let restored ← stored.mapM (restorePathOutput a o src pe.elf p)
  let gate := restored.map (pathOrNeededBytes a o src)
  let result := normal src raw
  let selected ← match result with
    | .ok r => some <$> Winner.selected a o src raw pe (r.val.move.clean,some r.val.move.clean)
    | .error _ => pure none
  let msg := match result with | .ok _ => "success" | .error e => e
  IO.println s!"whole={p.body==src} populated={(p.holes.filter (FileTrailer.hasData src)).size} qualifier={msg} stored={stored.isSome} restored-changed={restored != stored} prepared={gate.any (·.isOk)} restored-winner={selected.isSome && selected.map Prod.fst == restored} winner-valid={selected.any fun q => (validateBytes q.1).isOk}"
