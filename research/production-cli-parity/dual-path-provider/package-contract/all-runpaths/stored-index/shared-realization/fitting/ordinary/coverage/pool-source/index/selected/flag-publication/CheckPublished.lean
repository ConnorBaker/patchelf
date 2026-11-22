import PublishedMove
import SourceRepair
import CertifiedChoice
open Patchelf Elf ClassView MappedPathSet PoolSource StoredNeeded I386Image CLI Moved Requested Publication

private def inspect (src raw : ByteArray) : E Unit := do
  let ⟨some s,original⟩ ← getRead (pathNameSource src) | throw "no source role"
  let ⟨h⟩ ← demand (hasRequestRole s raw=true) "no original requested role"
  let _ ← blockedClass src raw s original h
  let _ ← noRepair src raw s
  return ()
def main (args : List String) : IO Unit := do
  match args with
  | ["--class",src] =>
    let original ← IO.FS.readBinFile src
    for text in ["$ORIGIN/../lib","$ORIGIN/"] do
      let decision := match inspect original text.toUTF8 with | .ok _ => "class refusal and no version repair proved" | .error msg => msg
      IO.println s!"{text} {decision}"
  | "--compare" :: src :: outputs =>
    let original ← IO.FS.readBinFile src
    for file in outputs do
      let out ← IO.FS.readBinFile file
      let answer ← IO.ofExcept (certify original "$ORIGIN/../lib".toUTF8 out)
      let selected ← IO.ofExcept (choose (.ok answer))
      unless selected.val == out do throw (IO.userError "priority changed the certified layout")
      IO.println s!"certified and selected {out.size} bytes"
  | ["--priority",file,request,output] =>
    let src ← IO.FS.readBinFile file
    let raw := request.toUTF8
    let args := PackageRpath.Publication.forceArgs raw output #[file]
    let opts : Options := {forceRpath:=true,outputPath:=some ⟨output⟩}
    let earlier ← (preferredPathOutput args opts src).toBaseIO
    let checked := (earlier.mapError toString) >>= certify src raw
    IO.println (if checked.isOk then "earlier candidate certified" else "earlier candidate declined")
    let winner ← IO.ofExcept (choose checked)
    publishPathOrNeeded args opts ⟨file⟩ src winner.val
    IO.println s!"published {winner.val.size} bytes"
  | ["--fallback",file,request,output] =>
    let src ← IO.FS.readBinFile file
    let r ← IO.ofExcept (choose (src:=src) (raw:=request.toUTF8) (.error "no earlier candidate"))
    IO.FS.writeBinFile output r.val
    IO.println s!"selected qualified fallback {r.val.size} bytes"
  | [file,request,output] =>
    let src ← IO.FS.readBinFile file
    let ⟨r,_⟩ ← IO.ofExcept (Publication.command src request.toUTF8)
    IO.FS.writeBinFile output r.move.clean
    IO.println s!"move and changed-file publication: {r.move.clean.size}"
  | _ => throw (IO.userError "expected source, operand and output")
