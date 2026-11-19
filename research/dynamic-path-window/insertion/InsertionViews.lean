import ObservedRemoval

namespace ElfDenotation.InsertionViews
open Growth Growth.FormatSpec DirectBoundary NameOnly.RuntimeCore SectionVersions
open ObservedRemoval

/-- Do the actual PHT bytes agree with the selected RX memory at the link address?
The two file origins may differ. This observation is made before loader writes. -/
def coherent (file : Buffer) (phoff address rows : Nat) (rx : RXProjection) : Bool :=
  decide (rx.address ≤ address ∧ address+56*rows ≤ rx.address+rx.width ∧
          phoff+56*rows ≤ file.size) &&
    (List.range (56*rows)).all fun j =>
      file.byte (phoff+j) == rx.bytes[address-rx.address+j]?.getD 0

theorem prefix_agreement (r : RXProjection) (oldOk : coherent old oldPh address rows r = true)
    (newOk : coherent new newPh address rows r = true) (hj : j < 56*rows) :
    old.byte (oldPh+j) = new.byte (newPh+j) := by
  simp only [coherent,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at oldOk newOk
  exact (oldOk.2 j (List.mem_range.mpr hj)).trans (newOk.2 j (List.mem_range.mpr hj)).symm

/-- Selected allocated PROGBITS code sections. Both the section and its unique
file-backed executable LOAD must read the same bytes. Addresses and extent
boundaries are observable, and the header order is free. -/
structure CodeRange where
  address : Nat
  bytes : ByteArray
  deriving DecidableEq

def code (file : Buffer) (image : SharedDocument.Image) : Except String (List CodeRange) := do
  let selected := image.sections.rows.filter fun row =>
    field row .kind == 1 && (field row .flags).testBit 1 && (field row .flags).testBit 2
  let ranges ← selected.mapM fun row => do
    let address := field row .address
    let size := field row .fileSize
    let offset := field row .offset
    let runtime ← mapExtent file image.programs address size
    let [owner] := image.programs.filter (fun p => p.kind.val == 1 && p.address.val ≤ address &&
        address+size ≤ p.address.val+p.fileSize.val) | throw "ambiguous executable section mapping"
    require (owner.flags.val.testBit 0) "code section LOAD lacks execute permission"
    require (offset+size ≤ file.size) "code section exceeds file"
    let bytes := extentBytes runtime
    require (bytes == ByteArray.mk (Array.ofFn fun j : Fin size => file.byte (offset+j.val)))
      "code section and LOAD disagree"
    return (⟨address,bytes⟩ : CodeRange)
  return ranges.mergeSort (fun a b => a.address ≤ b.address)

def pageView (file : Buffer) (im : SharedDocument.Image) (page rows : Nat) := do
  let rx ← projection file im page
  let address ← GlibcPHTObserver.image page 0 im
  return (address,rx,coherent file im.header.phoff.val address rows rx)

end ElfDenotation.InsertionViews
