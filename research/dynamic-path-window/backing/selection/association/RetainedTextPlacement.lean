import StationaryPoolChoice
import ByteDemandChoice
namespace ElfDenotation.RetainedTextPlacement
open Growth DirectBoundary NameOnly.RuntimeCore SharedLoadGeometry IsolatedLoad
open ScheduleAudit ScalarDescriptionProbe NoteSwapRemoval LocalRoles

/-- An observed string occurrence demands every byte through its terminator. -/
def occurrence (position : Nat) (text : RoleCore.Text) : List ByteDemandChoice.Demand :=
  (text.val++[0]).zipIdx.map fun (byte,j) => (position+j,byte)

def dynamicDemands (before : Boundary source) : List ByteDemandChoice.Demand :=
  before.image.dynamic.entries.tail.flatMap fun entry =>
    match entry.text with
    | none => []
    | some text => occurrence (before.image.dynamic.pool.offset+entry.row.2.1.val) text

/-- The actual decoded raw indices locate version filenames and every Aux name. -/
def versionDemands (before : Boundary source) : List ByteDemandChoice.Demand :=
  let pool := before.image.dynamic.pool.offset
  before.image.versions.flatMap fun entry =>
    occurrence (pool+entry.raw.file.val) entry.filename ++
      entry.aux.flatMap fun aux => occurrence (pool+aux.raw.name.val) aux.label

def demands (before : Boundary source) : List ByteDemandChoice.Demand :=
  let pool := before.image.dynamic.pool
  [(pool.offset,0),(pool.offset+pool.size-1,0)] ++ dynamicDemands before ++ versionDemands before

def significant (image : SharedDocument.Image) (i : Nat) : Bool :=
  match image.programs[i]? with
  | none => false
  | some row => row.kind.val == 1 || row.kind.val == 3 || row.kind.val == 6

def pair (base : Nat) (choice : ByteDemandChoice.Candidate count) : Nat × Nat :=
  match choice with
  | none => (0,0)
  | some (a,b) => (base+56*a.val,base+56*b.val)

/-- Interpret the checked source header updates without allocating target bytes. -/
def updatedByte (source : Buffer) (order : ByteOrder) (updates : List (OffsetUpdate source.size)) (i : Nat) : UInt8 :=
  let updated := applyAssignments (updates.map (OffsetUpdate.assignment order)) source.bytes
  if h : i < source.size then updated ⟨i,h⟩ else 0

/-- Source byte-demand agreement is the single representation criterion. -/
def selectTextOrder (source : Buffer) (before : Boundary source)
    (updates : List (OffsetUpdate source.size)) : Except String {p : Nat × Nat //
      ∃ choice : ByteDemandChoice.Candidate before.image.programs.length,
        p = pair before.image.header.phoff.val choice ∧
        ByteDemandChoice.accepts before.image.header.phoff.val (updatedByte source before.image.order updates)
          (significant before.image) (demands before) choice = true} := do
  let image := before.image
  let base := image.header.phoff.val
  require (image.header.phentsize.val == 56 && image.header.phnum.val == image.programs.length &&
    base+56*image.programs.length ≤ source.size) "PHT exchange out of range"
  let chosen ← ByteDemandChoice.select base image.programs.length
    (updatedByte source image.order updates) (significant image) (demands before)
  return ⟨pair base chosen.val,chosen.val,rfl,chosen.property⟩

def candidate (source : Buffer) (before : Boundary source) (rw : Program) (sink budget : Nat) :
    Except String (Nat × Nat) := do
  require (source.size ≤ sink && sink+rw.fileSize.val ≤ budget) "budget"
  let pool := before.image.dynamic.pool
  let poolOffset ← mapped (segments (BackingMapping.programs before.image.programs rw sink)) pool.address pool.size
  require (poolOffset == pool.offset) "pool moves"
  let fields := offsetFields before.image rw sink
  if good : GoodOffsets source.size fields then
    let updates := offsetUpdates fields good
    selectTextOrder source before updates
  else throw "offset bounds"


/-- Search in ascending order, constructing bytes only for the selected layout. -/
def firstFeasible (test : Nat → Option α) (step : Nat) : Nat → Nat → Option (Nat × α)
  | 0, _ => none
  | count+1, start =>
    match test start with
    | some order => some (start,order)
    | none => firstFeasible test step count (start+step)

theorem firstFeasible_complete (test : Nat → Option α) (step count start : Nat)
    (available : ∃ k < count, (test (start+k*step)).isSome) :
    ∃ sink order, firstFeasible test step count start = some (sink,order) ∧ test sink = some order ∧
      ∃ k < count, sink = start+k*step := by
  induction count generalizing start with
  | zero => obtain ⟨_,impossible,_⟩ := available; omega
  | succ count ih =>
    cases found : test start with
    | some order => exact ⟨_,_,by simp [firstFeasible,found],found,0,by omega,by simp⟩
    | none =>
      obtain ⟨k,bound,hit⟩ := available
      cases k with
      | zero => simp [found] at hit
      | succ k =>
        have remaining : ∃ j < count, (test (start+step+j*step)).isSome :=
          ⟨k,by omega,by simpa [Nat.succ_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hit⟩
        obtain ⟨sink,order,selected,hit,j,inside,atSink⟩ := ih (start+step) remaining
        exact ⟨sink,order,by simpa [firstFeasible,found] using selected,hit,j+1,by omega,
          by simpa [Nat.add_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using atSink⟩

def construct (source : Buffer) (before : Boundary source) (page budget : Nat) : Except String Buffer := do
  let [rw] := before.image.programs.filter (fun p => p.kind.val == 1 && p.flags.val == 6)
    | throw "expected one writable LOAD"
  require (before.image.header.kind.val == 3 && before.image.header.machine.val == 183 &&
    before.image.header.phentsize.val == 56 && before.image.header.shentsize.val == 64 &&
    !(before.image.programs.any fun p => p.kind.val == 6) && rw.alignment.val > 0 &&
    page > 0 && rw.alignment.val % page == 0 &&
    rw.offset.val % rw.alignment.val == rw.address.val % rw.alignment.val) "source alignment or row width"
  let start := CongruentPlacement.afterHeaderPage source.size rw.address.val rw.alignment.val before.image.header.phoff.val page
  require (start+rw.fileSize.val ≤ budget) "insufficient output budget"
  let count := (budget-(start+rw.fileSize.val))/rw.alignment.val+1
  let test := fun sink => (candidate source before rw sink budget).toOption
  let some (sink,a,b) := firstFeasible test rw.alignment.val count start
    | throw "no admitted placement preserves retained dynamic strings"
  let target := (← PreparedRemoval.prepare source before rw sink budget).val
  return exchange target a b

def realize (source : Buffer) (page budget : Nat) :=
  ObservedRemoval.realizeWith source page budget fun before _ _ => construct source before page budget
end ElfDenotation.RetainedTextPlacement
