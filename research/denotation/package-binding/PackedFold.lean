import Batteries.Tactic.OpenPrivate
import Editor.Dynamic

open Editor Header Dynamic
open private Image Image.ps Image.value Image.relativeFold Image.relocationReads Image.versionReadings
  Image.versionFrameQuery Image.placementReads sourcePages image VersionState.raw VersionState.agrees VersionLabel
  versionAccepts from Editor.Dynamic

private def inspect (b : ByteArray) (bias : Nat) := do
  let v ← image b
  let f := format b
  let trace := Image.relativeFold v f [4096] ([] : List (Nat × Nat)) fun all dest _ current => do
    return (dest.pos,((← current)+bias)%f.limit) :: all
  let (some program,results) ← trace.run.run b | throw "missing packed program"
  let partialTrace := Image.relativeFold v f [4096] ([] : List Nat) fun all dest _ _ => pure (dest.pos::all)
  let (_,ds) ← partialTrace.run.run b
  let all ← Image.relocationReads v b [4096] true []
  let pages := sourcePages (Image.ps v) none
  let state ← Image.versionReadings v b pages
  let some initial := (VersionState.raw state).lookup ((0x6fffffff,some (Sum.inr (false,4096))) : VersionLabel)
    | throw "missing version words"
  let frame := (Image.versionFrameQuery v b.size initial).run.run b
  return (v,state,frame,program,results,ds,all.destinations.length,trace.run.spans b,partialTrace.run.spans b)

def main (args : List String) : IO Unit := do
  let [source,edited,other,debug,vers] := args | throw (IO.userError "ORIGINAL EDITED CHANGED_ADDEND DEBUG VERSYM")
  let src ← IO.FS.readBinFile source
  let fresh ← IO.FS.readBinFile edited
  let changed ← IO.FS.readBinFile other
  let bias := 0x101230000
  let (v,s,frame,t,words,ds,all,loads,only) ← IO.ofExcept (inspect src bias)
  let (_,a,out,_,freshWords,_,_,_,_) ← IO.ofExcept (inspect fresh bias)
  let (v',c,contrast,_,altWords,_,_,_,_) ← IO.ofExcept (inspect changed bias)
  let target := 0x30e48
  let keep ← IO.ofExcept (Image.placementReads v src)
  unless words.lookup target == some (bias+target) && altWords.lookup target == some (bias+target+1) &&
      ds == words.map Prod.fst && ds.length == 4 && all == 19 && t.len == 32 &&
      loads.length == 8 && only.length == 4 && words == freshWords && frame.toOption.isSome &&
      frame.toOption == out.toOption && frame.toOption == contrast.toOption && VersionState.agrees s a && VersionState.agrees s c &&
      !versionAccepts src changed v' keep.2 (some (sourcePages (Image.ps v) none,s)) do
    throw (IO.userError "unexpected current-word, binding or independent original-byte observation")
  for file in [debug,vers] do
    let (_,_,refused,_,_,allD,_,_,_) ← IO.ofExcept (inspect (← IO.FS.readBinFile file) bias)
    unless allD.length == 5 && (match refused with
      | .error why => why == "startup writer reaches a version or relocation input"
      | _ => false) do throw (IO.userError "expected the added target at the DYNAMIC input")
  IO.println "4 packed stores, 19 total; 8 versus 4 reads. Binding held across addends; independent raw subscriber distinguishes them."
