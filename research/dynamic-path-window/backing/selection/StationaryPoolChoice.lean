import NoteSwapRemoval
import BackingMapping
import EmitPrefixByte

namespace ElfDenotation.StationaryPoolChoice
open Growth DirectBoundary NameOnly.RuntimeCore SharedLoadGeometry IsolatedLoad ScheduleAudit ScalarDescriptionProbe NoteSwapRemoval

/-- Interpret the source header words at just the two coordinates demanded by
the pool reader. A proposed row exchange changes the origins of those bytes. -/
def compatible (source : Buffer) (order : ByteOrder) (updates : List (OffsetUpdate source.size))
    (start width a b : Nat) : Bool :=
  let last := start+width-1
  let firstOrigin := origin a b start
  let lastOrigin := origin a b last
  if h : 0 < width ∧ start+width ≤ source.size ∧ firstOrigin < source.size ∧ lastOrigin < source.size then
    let bytes := applyAssignments (updates.map (OffsetUpdate.assignment order)) source.bytes
    bytes ⟨firstOrigin,h.2.2.1⟩ == 0 && bytes ⟨lastOrigin,h.2.2.2⟩ == 0
  else false

/-- Compatibility computed on source coordinates suffices for the actual
emitted reads under either chosen row order, even when a write overlaps a NUL. -/
theorem emitted_endpoints (p : Placement source edited budget)
    (made : makePlacement source edited old extent sink budget fields = .ok p)
    (good : GoodOffsets source.size fields)
    (agree : compatible source order (offsetUpdates fields good) start width a b = true) :
    let target := exchange (emit order p) a b
    target.byte start = 0 ∧ target.byte (start+width-1) = 0 := by
  have same : p.updates = offsetUpdates fields good := by
    unfold makePlacement at made
    repeat' first | split at made | cases made
    rfl
  rw [← same] at agree
  unfold compatible at agree
  dsimp only at agree
  split at agree
  next h =>
    simp only [Bool.and_eq_true,beq_iff_eq] at agree
    have grows : source.size ≤ (emit order p).size := by
      change source.size ≤ p.sink+p.width
      have := p.placed
      omega
    have first : start < (emit order p).size := by omega
    have last : start+width-1 < (emit order p).size := by omega
    simpa only [exchange,Buffer.byte,first,last,↓reduceDIte] using
      And.intro ((prefix_byte p _ h.2.2.1).trans agree.1) ((prefix_byte p _ h.2.2.2).trans agree.2)
  next => contradiction

/-- A successful search carries the two-byte compatibility equation it used. -/
def selectOrder (image : SharedDocument.Image) (length : Nat) (accepts : Nat → Nat → Bool) :
    Except String {pair : Nat × Nat // accepts pair.1 pair.2 = true} := do
  if fixed : accepts 0 0 then return ⟨(0,0),fixed⟩
  let rows := image.programs
  let [(_,note)] := rows.zipIdx.filter (fun (row,_) => row.kind.val == 4)
    | throw "expected one NOTE"
  let base := image.header.phoff.val
  require (image.header.phentsize.val == 56 && image.header.phnum.val == rows.length &&
    base+56*rows.length ≤ length) "PHT exchange out of range"
  let candidates := rows.zipIdx.findSome? fun (row,i) =>
    let crossesLoad := row.kind.val == 1 && rows.zipIdx.any (fun (p,j) =>
      p.kind.val == 1 && min i note < j && j < max i note)
    if crossesLoad then none
    else if ok : accepts (base+56*i) (base+56*note) then
      some (⟨(base+56*i,base+56*note),ok⟩ : {pair : Nat × Nat // accepts pair.1 pair.2 = true})
    else none
  let some chosen := candidates | throw "no admitted header order preserves the string table endpoints"
  return chosen

/-- Search fixed order, then single NOTE exchanges that keep the LOAD sequence.
The search uses only source rows, their encoded writes, and the page constraint. -/
def choose (source : Buffer) (before : Boundary source) (page : Nat) : Except String (Nat × Nat) := do
  let image := before.image
  let rows := image.programs
  let [rw] := rows.filter (fun row => row.kind.val == 1 && row.flags.val == 6)
    | throw "expected one writable LOAD"
  let pool := image.dynamic.pool
  let sink := CongruentPlacement.afterHeaderPage source.size rw.address.val rw.alignment.val image.header.phoff.val page
  let mappedPool ← mapped (segments (BackingMapping.programs rows rw sink)) pool.address pool.size
  require (mappedPool == pool.offset) "pool moves with writable backing"
  let fields := offsetFields image rw sink
  if good : GoodOffsets source.size fields then
    let accepts := compatible source image.order (offsetUpdates fields good) pool.offset pool.size
    return (← selectOrder image source.size accepts).val
  else throw "ELF64 header offset out of bounds"

/-- The candidate bytes observed by the public removal caller. -/
def construct (source : Buffer) (before : Boundary source) (page budget : Nat) : Except String Buffer := do
  let (a,b) ← choose source before page
  let target := (← ScopedBackingRemoval.separate before page budget true).val
  return exchange target a b

def realize (source : Buffer) (page budget : Nat) :=
  ObservedRemoval.realizeWith source page budget fun before _ _ => construct source before page budget
end ElfDenotation.StationaryPoolChoice
