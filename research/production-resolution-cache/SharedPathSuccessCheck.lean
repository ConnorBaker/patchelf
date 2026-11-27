import SharedPathSuccess
import PathPredictionCheck

open Editor Editor.Header ElfTheory SharedRealization

private def absent? (src : ByteArray) (extra : List Area) (policy : Retirement) :
    Option (PLift (NoOffer src extra policy false)) := do
  match a : source? src false with
  | none => return ⟨by simp [NoOffer,a]⟩
  | some o =>
    match b : o.storage? policy with
    | none => return ⟨by simp [NoOffer,a,b]⟩
    | some areas =>
      if h : o.available extra policy areas then none
      else return ⟨by simpa [NoOffer,a,b] using h⟩

private def prediction (src name : ByteArray) (force : Bool) (policy : Retirement) (extra : List Area) (stay : Bool) :
    Option {out // (SharedPath.set? src name force policy extra).map Subtype.val = some out} := do
  let prior : PLift (stay = true → NoOffer src extra policy false) ←
    if h : stay = true then (absent? src extra policy).map (fun q => ⟨fun _ => q.down⟩)
    else some ⟨fun e => (h e).elim⟩
  let ⟨o,source⟩ ← (source? src stay).attach
  let ⟨external,storage⟩ ← (o.storage? policy).attach
  if available : o.available extra policy external then
    let w ← PathPredictionCheck.witness? o.old o.s o.t o.labels (o.writes policy) name force extra
    return ⟨_,SharedPath.from_source source storage available prior.down w.found w.chosen w.facts w.bounds w.kept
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
  let predicted := (slide <|> stay).map Subtype.val
  unless predicted.isSome == (expected == "accept") && predicted == (SharedPath.set? src name false policy extra).map Subtype.val do
    throw (IO.userError s!"source witness differs from expectation on {input}")
  IO.println s!"{input} {mode} offset {rest.head?}: first witness={slide.isSome}, fallback witness={stay.isSome}, bytes={predicted.map ByteArray.size}"
