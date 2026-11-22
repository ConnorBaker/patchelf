import ClassNormal
import ClassDecision
open Patchelf Elf ClassView CLI Moved.Publication PackageRpath.Publication
def main (args : List String) : IO Unit := do
  let [file,expected,directory] := args | throw (IO.userError "SOURCE EMITTED SCRATCH_DIRECTORY")
  let raw := "$ORIGIN/../lib".toUTF8
  let src ← IO.FS.readBinFile file
  let emitted ← IO.FS.readBinFile expected
  let pe ← IO.ofExcept ((parse src).mapError parseErrorMessage)
  let p := FileTrailer.split src pe.elf
  let a := forceArgs raw "" #[file]
  let o : Options := {forceRpath:=true}
  let stored := storedMode? src raw pe.elf true
  let restored ← stored.mapM (restorePathOutput a o src pe.elf p)
  let generic ← stored.mapM (fun body => IO.ofExcept (FileTrailer.restore src pe.elf p body))
  let gate := restored.map (pathOrNeededBytes a o src)
  let result := normal src raw
  let selected ← match result with
    | .ok r => some <$> Winner.selected a o src raw pe (r.val.move.clean,some r.val.move.clean)
    | .error _ => pure none
  let msg := match result with | .ok _ => "success" | .error e => e
  if let some rawBody := stored then
    let d : System.FilePath := directory
    IO.FS.writeBinFile (d / "raw") rawBody
    if let some b := generic then IO.FS.writeBinFile (d / "generic") b
    let some hole := p.holes[0]? | throw (IO.userError "expected first hole")
    let other := rawBody.set! hole.start 193
    let displaced ← IO.ofExcept (FileTrailer.restore src pe.elf p other)
    IO.FS.writeBinFile (d / "alternative-body") other
    IO.FS.writeBinFile (d / "displaced") displaced
  IO.println s!"whole={p.body==src} populated={(p.holes.filter (FileTrailer.hasData src)).size} public-bytes={selected.map Prod.fst == some emitted} generic-size={generic.map ByteArray.size} restored-size={restored.map ByteArray.size} generic-winner={generic == some emitted} qualifier={msg} stored={stored.isSome} restored-changed={restored != stored} prepared={gate.any (·.isOk)} restored-winner={selected.isSome && selected.map Prod.fst == restored} winner-valid={selected.any fun q => (validateBytes q.1).isOk}"
