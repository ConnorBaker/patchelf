import DedicatedPathSuccess
import PathPredictionCheck

open Editor Editor.Header ElfTheory DedicatedSource DedicatedRealization
open scoped DedicatedPathRoots
open private fromE from DedicatedResources

/-- The witness obtains its inputs without running either complete edit. -/
private def prediction (src name : ByteArray) (force : Bool) (policy : Retirement) :
    Option {out // (DedicatedPath.set? src name force policy).map Subtype.val = some out} := do
  let ⟨o,source⟩ ← (source? src).attach
  let ⟨external,storage⟩ ← (o.storage? policy).attach
  if available : o.available [] policy external then
    let w ← PathPredictionCheck.witness? o.old o.s o.t o.labels (o.writes policy) name force []
    return ⟨_,DedicatedPath.from_source source storage available w.found w.chosen w.facts w.bounds w.kept w.before
      w.change w.here w.other w.names w.orig w.chosenSlot w.enrolled w.geometry w.notes⟩
  else none

def main (args : List String) : IO Unit := do
  for file in args do
    let src ← IO.FS.readBinFile file
    let name := "$ORIGIN/z".toUTF8
    for policy in [Retirement.named,.elected] do
      let some predicted := prediction src name false policy | throw (IO.userError s!"no source witness on {file}")
      let observed := (DedicatedPath.set? src name false policy).map Subtype.val
      unless observed == some predicted.val do throw (IO.userError "ordinary entry differed")
      let some old := Addition.agreedPath? src | throw (IO.userError "original path absent")
      if (prediction src old false policy).isSome || (prediction src name true policy).isSome then
        throw (IO.userError "no-change or opposite mode admitted")
      IO.println s!"{file}: {predicted.val.size} predicted bytes agree, unchanged request and opposite mode outside theorem"
