import PreparedDynamicHeaders
import ObservedRemoval
open ElfDenotation Growth Growth.FormatSpec NameOnly.RuntimeCore DirectBoundary IsolatedLoad

def main (args : List String) : IO Unit := do
  let [input,sinkText,budgetText] := args | throw (IO.userError "INPUT SINK BUDGET")
  let some sink := sinkText.toNat? | throw (IO.userError "sink")
  let some budget := budgetText.toNat? | throw (IO.userError "budget")
  let src := Buffer.ofByteArray (← IO.FS.readBinFile input)
  let result : Except String String := do
    let b ← readBoundary src
    let [rw] := b.image.programs.filter (fun r => r.kind.val == 1 && r.flags.val == 6)
      | throw "expected one writable LOAD"
    let dyn := b.image.layout.program
    let h := b.image.header
    let fields := offsetFields b.image rw sink
    let srcOK := FixedRootRemoval.leadingPath (b.image.dynamic.rows.map fun r => r.1.val) &&
      FixedRootRemoval.tightExtent b.image.dynamic.rows.length dyn.fileSize.val dyn.memorySize.val &&
      decide (64 ≤ h.phoff.val ∧ 64 ≤ h.shoff.val ∧ sink < 256^8 ∧
        rw.offset.val ≤ dyn.offset.val ∧ dyn.offset.val+dyn.fileSize.val ≤ rw.offset.val+rw.fileSize.val ∧
        rw.address.val ≤ dyn.address.val ∧ dyn.offset.val-rw.offset.val = dyn.address.val-rw.address.val ∧
        h.phoff.val+56*b.image.programs.length ≤ src.size ∧ h.shoff.val+64*b.image.sections.rows.length ≤ src.size ∧
        rw.offset.val+rw.fileSize.val ≤ src.size ∧ src.size ≤ sink ∧ sink+rw.fileSize.val ≤ budget ∧
        GoodOffsets src.size fields) &&
      decide (h.phoff.val+56*b.image.programs.length ≤ h.shoff.val ∨
        h.shoff.val+64*b.image.sections.rows.length ≤ h.phoff.val) &&
      decide (fields.Pairwise (fun a b => a.1+8 ≤ b.1 ∨ b.1+8 ≤ a.1))
    if !srcOK then throw "source geometry outside theorem"
    let target ← PreparedRemoval.prepare src b rw sink budget
    let (order,header) ← runtimeHeader target.val
    let programs ← readPrograms target.val order header
    let rows ← readDynamic target.val order programs
    let entries (xs : List NameOnly.RuntimeCore.Dynamic) := xs.map fun r => (r.1.val,r.2.1.val)
    let tailOK := entries rows == entries b.image.dynamic.rows.tail
    let endpoint := b.image.dynamic.pool.offset
    let head := target.val.byte endpoint
    let last := target.val.byte (endpoint+b.image.dynamic.pool.size-1)
    let sourceAddress ← GlibcPHTObserver.image 65536 0 b.image
    let sourceRX ← ObservedRemoval.projection src b.image 65536
    let after := match readBoundary target.val with
      | .error e => e
      | .ok a => s!"{JointOperationSpecification.removeChecks b a}, PHT {sourceAddress}/{GlibcPHTObserver.image 65536 0 a.image}, same RX {ObservedRemoval.projection target.val a.image 65536 == (Except.ok sourceRX : Except String ObservedRemoval.RXProjection)}"
    return s!"source conditions {srcOK}, bytes {target.val.size}, runtime tail {tailOK}, pool endpoints {head}/{last}, Boundary {after}"
  match result with
  | .error e => throw (IO.userError e)
  | .ok report => IO.println report
