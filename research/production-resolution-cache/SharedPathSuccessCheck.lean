import SharedPathSuccess
import PathPredictionCheck

open Editor Editor.Header ElfTheory SharedRealization

private def prediction (src name : ByteArray) (force : Bool) (policy : Retirement) (extra : List Area) (stay : Bool) :
    Option {out // (SharedPath.candidate? src name force policy extra stay).map Subtype.val = some out ∧
      (SharedPath.set? src name force policy extra).isSome} := do
  let ⟨o,source⟩ ← (source? src stay).attach
  let ⟨external,storage⟩ ← (o.storage? policy).attach
  if available : o.available extra policy external then
    let w ← PathPredictionCheck.witness? o.old o.s o.t o.labels (o.writes policy) name force extra
    return ⟨_,SharedPath.from_source source storage available w.found w.chosen w.facts w.bounds w.kept
      w.before w.change w.here w.other w.names w.orig w.chosenSlot w.enrolled w.geometry w.notes w.paid⟩
  else none

def main (args : List String) : IO Unit := do
  let input :: mode :: expected :: rest := args | throw (IO.userError "expected file, named/elected, accept/refuse and optional byte offset")
  let policy ← match mode with
    | "named" => pure DedicatedRealization.Retirement.named | "elected" => pure DedicatedRealization.Retirement.elected | _ => throw (IO.userError mode)
  let src ← IO.FS.readBinFile input
  let extra := (rest.head? >>= String.toNat?).toList.map (Area.mk · 1)
  let name := "$ORIGIN/z".toUTF8
  let slide := prediction src name false policy extra false
  let stay := prediction src name false policy extra true
  let advancing := slide.map Subtype.val
  let stationary := stay.map Subtype.val
  let predicted := advancing <|> stationary
  unless advancing == (SharedPath.candidate? src name false policy extra false).map Subtype.val &&
      stationary == (SharedPath.candidate? src name false policy extra true).map Subtype.val do
    throw (IO.userError s!"independent per-placement prediction differs on {input}")
  unless predicted.isSome == (expected == "accept") && predicted == (SharedPath.set? src name false policy extra).map Subtype.val do
    throw (IO.userError s!"source witness differs from expectation on {input}")
  IO.println s!"{input} {mode} offset {rest.head?}: advancing={slide.isSome}, stationary={stay.isSome}, bytes={predicted.map ByteArray.size}"
