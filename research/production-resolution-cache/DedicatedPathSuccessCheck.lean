import DedicatedPathSuccess

open Editor Editor.Header ElfTheory DedicatedSource DedicatedRealization
open scoped DedicatedPathRoots
open private fromE from DedicatedResources

/-- The witness obtains its inputs without running either complete edit. -/
private def prediction (src name : ByteArray) (force : Bool) (policy : Retirement) :
    Option {out // (DedicatedPath.set? src name force policy).map Subtype.val = some out} := do
  let ⟨o,source⟩ ← (source? src).attach
  let ⟨external,storage⟩ ← (o.storage? policy).attach
  let ⟨found,foundEq⟩ ← fromE (Section.Scope.lookup? (o.s.rows,o.labels.file.bytes src) ".dynstr".toUTF8)
  let ⟨strings,strEq⟩ ← found.attach
  let ⟨link,chosen⟩ ← o.s.rows[o.old.root.named.info]?.attach
  let ⟨old,before⟩ ← (Addition.agreedPath? src).attach
  let [i] := NeededRead.values o.old.rows (Addition.pathSelection force).tag | none
  let b := emit src (o.writes policy)
  let ⟨mid,orig⟩ ← (Removal.original? b).attach
  let ⟨s,slot⟩ ← (PathFitting.acquire? b mid (Addition.pathSelection force).tag name).attach
  let ⟨spans,enrolled⟩ ← (Addition.enrolled? mid mid.rows s.writes true false).attach
  let [va] := NeededRead.values (Removal.key mid.rows) 5 | none
  let [len] := NeededRead.values (Removal.key mid.rows) 10 | none
  let sons ← Removal.roleNames 14 mid.tables mid.rows
  if h : o.available [] policy external ∧ DedicatedPathRoots.Facts o.old o.s o.t o.labels strings link ∧
      (∀ a ∈ PathTransport.payloads o.old, a.stop ≤ src.size) ∧ preserves src (PathTransport.payloads o.old) (o.writes policy) ∧
      old ≠ name ∧ NeededRead.values o.old.rows (Addition.pathSelection force).tag = [i] ∧
      NeededRead.values o.old.rows (Addition.pathSelection (!force)).tag = [] ∧
      (Addition.pathSelection force).read o.old = some [[old],[old],[old]] ∧
      OriginalFitting.Geometry force mid s spans va len sons ∧ OriginalFitting.NoteFrame b s.writes then
    have ⟨available,facts,bounds,kept,change,here,other,names,geometry,notes⟩ := h
    return ⟨emit b s.writes,DedicatedPath.from_source source storage available (foundEq.trans (congrArg Except.ok strEq))
      chosen facts bounds kept before change here other names orig slot enrolled geometry notes⟩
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
