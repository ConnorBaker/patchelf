import Batteries.Tactic.OpenPrivate
import Editor.Dynamic

open Editor Dynamic
open private Image Image.ps Image.references Image.operandQuery Image.versionReadings
  Image.versionFrameQuery sourcePages image VersionState VersionState.raw VersionState.agrees VersionLabel
  Role.isPath Operand.role Reference.toOperand Reference.name from Editor.Dynamic

private def trace (input : ByteArray) := do
  let v ← image input
  let state ← Image.versionReadings v input (sourcePages (Image.ps v) none)
  let some initial := (VersionState.raw state).lookup ((0x6fffffff,some (Sum.inr (false,4096))) : VersionLabel)
    | throw "no initialized version reading"
  let query := (Image.versionFrameQuery v input.size initial).run
  let frame ← query.run input
  let areas := query.spans input
  let operands := (Image.operandQuery v input.size).run.spans input
  let refs ← Image.references v input
  let names := refs.filterMap fun r =>
    if Role.isPath (Operand.role (Reference.toOperand r)) then none else some ((Reference.name r).size+1)
  return (state,frame,(frame.2.1.length,frame.2.2.length,areas.length,(areas.map Header.Area.len).sum),
    (operands.length,(operands.map Header.Area.len).sum,names.length,names.sum))

/-- Compare two successful acquisitions whose initial version statements agree. Count fetched
    ranges and lengths with repeats. The second row partitions the repeated name-reader work. -/
def main (args : List String) : IO Unit := do
  let [src,out,answer] := args | throw (IO.userError "expected ORIGINAL PROPOSED eq|ne")
  unless ["eq","ne"].contains answer do throw (IO.userError "unknown comparison")
  let (old,left,lo,ln) ← IO.ofExcept (trace (← IO.FS.readBinFile src))
  let (fresh,right,ro,rn) ← IO.ofExcept (trace (← IO.FS.readBinFile out))
  let same := VersionState.agrees old fresh
  unless VersionState.raw old == VersionState.raw fresh && same == (answer == "eq") && same == (left == right) do
    throw (IO.userError s!"unexpected final-file version acceptance on {src}, {out}")
  IO.println s!"Version frame {answer}; (controls, values, fetches, bytes) {lo} / {ro}"
  IO.println s!"(operand fetches, bytes, nonpath strings, bytes through NUL) {ln} / {rn}"
