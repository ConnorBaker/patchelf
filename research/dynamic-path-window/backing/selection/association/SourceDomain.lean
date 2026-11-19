import Mathlib.Tactic.MkIffOfInductiveProp
import PreparedAssociation
import RetainedTextPlacement
open ElfDenotation Growth Growth.FormatSpec DirectBoundary NameOnly.RuntimeCore IsolatedLoad
open ScheduleAudit ScalarDescriptionProbe PreparedRemoval SectionVersions LocalRoles RetainedTextPlacement
local instance (im : SharedDocument.Image) : Decidable (SeparateTables im) := by
  unfold SeparateTables; infer_instance
local instance (im : SharedDocument.Image) (rw : Program) (sink index : Nat) :
    Decidable (StationarySectionWindow im rw sink index) := by
  unfold StationarySectionWindow; infer_instance
mk_iff_of_inductive_prop ElfDenotation.PreparedRemoval.AssociatedProfile profile_iff
local instance (b : Boundary src) (rw : Program) (sink budget : Nat) :
    Decidable (AssociatedProfile src b rw sink budget) :=
  decidable_of_iff _ (profile_iff src b rw sink budget).symm

/-- Evaluate source hypotheses independently of the writer and its selected pair. -/
def main (args : List String) : IO Unit := do
  let [input, budgetText] := args | throw (IO.userError "INPUT BUDGET")
  let some budget := budgetText.toNat? | throw (IO.userError "budget")
  let src := Buffer.ofByteArray (← IO.FS.readBinFile input)
  let r : Except String String := do
    let b ← readBoundary src
    let [rw] := b.image.programs.filter (fun p => p.kind.val == 1 && p.flags.val == 6)
      | throw "source lacks unique RW LOAD"
    let page := 65536
    let h := b.image.header
    let shape := h.kind.val == 3 && h.machine.val == 183 && h.phentsize.val == 56 && h.shentsize.val == 64 &&
      !(b.image.programs.any fun p => p.kind.val == 6) && rw.alignment.val > 0 &&
      page > 0 && rw.alignment.val % page == 0 && rw.offset.val % rw.alignment.val == rw.address.val % rw.alignment.val
    let start := CongruentPlacement.afterHeaderPage src.size rw.address.val rw.alignment.val h.phoff.val page
    let count := (budget-(start+rw.fileSize.val))/rw.alignment.val+1
    let n := b.image.programs.length
    let orders : List (ByteDemandChoice.Candidate n) :=
      none :: (List.finRange n).flatMap fun i => (List.finRange n).map fun j => some (i,j)
    let dyn := b.image.layout.program
    let pool := b.image.dynamic.pool
    let globals := shape && h.phnum.val == n && decide (start+rw.fileSize.val ≤ budget ∧
      dyn.offset.val+(dyn.fileSize.val-16) ≤ src.size ∧ h.phoff.val+56*n ≤ src.size ∧ rw.offset.val+rw.fileSize.val ≤ src.size)
    let solutions := (List.range count).map fun k =>
      let sink := start+k*rw.alignment.val
      let fields := offsetFields b.image rw sink
      let profile := decide (AssociatedProfile src b rw sink budget)
      let stationary := mapped (segments (BackingMapping.programs b.image.programs rw sink)) pool.address pool.size == .ok pool.offset
      let hits := if good : GoodOffsets src.size fields then orders.countP (fun c =>
        ByteDemandChoice.accepts h.phoff.val (updatedByte src b.image.order (offsetUpdates fields good))
          (significant b.image) (demands b) c) else 0
      (sink,profile,stationary,hits)
    let profiles := solutions.all fun (_,profile,_,_) => profile
    let hits := solutions.filterMap fun (sink,profile,stationary,orders) =>
      if profile && stationary && orders > 0 then some (sink,orders) else none
    return s!"global source conditions {globals}; grid size {count}; all source profiles {profiles}; feasible (sink, orientations) {hits}"
  match r with
  | .ok x => IO.println x
  | .error e => throw (IO.userError e)
