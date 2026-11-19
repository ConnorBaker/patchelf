import InsertionViews
import PathWindowEdit

namespace ElfDenotation.InsertionContext
open Growth Growth.FormatSpec DirectBoundary NameOnly.RuntimeCore SectionVersions SharedDocument
open ObservedRemoval

structure Watch where
  address : Nat
  size : Nat
  deriving DecidableEq

/-- A source-elected adjacent allocated payload, rather than a chosen marker offset. -/
def watch (_source : Buffer) (before : Boundary _source) : Except String Watch := do
  let ending := before.image.layout.program.address.val + before.image.layout.program.memorySize.val
  let [row] := before.image.sections.rows.filter (fun row =>
    field row .kind == 1 && (field row .flags).testBit 1 &&
      field row .fileSize > 0 && field row .address == ending)
    | throw "unique adjacent allocated PROGBITS watch required"
  return ⟨field row .address, field row .fileSize⟩

structure Observation where
  watched : ByteArray
  code : List InsertionViews.CodeRange
  pages : List (Nat × Nat × Nat × Nat)
  deriving DecidableEq

/-- Actual file interpretation of the elected context. Root labels are qualified
against THIS file's selected DYNAMIC, so their relocated numeric values are not
retained by equality. Static permissions are pre-write and post-seal obligations;
this does not interpret relocation execution or arbitrary code references. -/
def observe (file : Buffer) (doc : Boundary file) (elected : Watch) : Except String Observation := do
  let image := doc.image
  let [row] := image.sections.rows.filter (fun row =>
    field row .kind == 1 && (field row .flags).testBit 1 &&
      field row .fileSize == elected.size && field row .address == elected.address)
    | throw "elected allocated PROGBITS watch missing or ambiguous"
  require (elected.size > 0) "empty watch"
  let watched ← mapExtent file image.programs elected.address elected.size
  let off := field row .offset
  require (off + elected.size ≤ file.size) "watch section outside file"
  require (extentBytes watched == ByteArray.mk (Array.ofFn fun i : Fin elected.size =>
    file.byte (off+i.val))) "watch section and LOAD disagree"
  let (_,gotOff,_) ← PathWindowEdit.qualifiedSites file doc
  let _ ← PathWindowEdit.poolSectionSite file doc
  let [got] := (image.sections.rows.zip image.sections.names).filter
    (fun pair => pair.2.val == ".got".toUTF8.data.toList)
    | throw "unique named GOT required"
  let gotMemory ← mapExtent file image.programs (field got.1 .address) 8
  require (extentBytes gotMemory == ByteArray.mk (Array.ofFn fun i : Fin 8 =>
    file.byte (gotOff+i.val))) "GOT0 file and LOAD disagree"
  let code ← InsertionViews.code file image
  let dynamic := image.layout.program
  let address := dynamic.address.val
  let size := dynamic.memorySize.val
  require (size > 0 && dynamic.fileSize.val == size) "nonempty file-backed DYNAMIC required"
  let [owner] := image.programs.filter (fun p => p.kind.val == 1 &&
    p.address.val ≤ address && address+size ≤ p.address.val+p.fileSize.val)
    | throw "unique complete DYNAMIC LOAD required"
  require (owner.flags.val.testBit 1 && dynamic.flags.val.testBit 1)
    "DYNAMIC lacks pre-seal write permission"
  require (address+size ≤ owner.address.val+owner.memorySize.val)
    "DYNAMIC outside writable LOAD memory extent"
  require (owner.offset.val + (address-owner.address.val) == dynamic.offset.val)
    "DYNAMIC file and LOAD origins disagree"
  let [relro] := image.programs.filter (fun p => p.kind.val == 0x6474e552)
    | throw "unique GNU_RELRO required"
  let lo := relro.address.val
  let hi := lo+relro.memorySize.val
  require (lo ≤ address && address+size ≤ hi) "DYNAMIC outside nominal RELRO"
  let pages ← [4096,16384,65536].mapM fun page => do
    let start := lo/page*page
    let stop := hi/page*page
    require (start ≤ address && address+size ≤ stop) "DYNAMIC outside rounded RELRO"
    let (pht,_,coherent) ← InsertionViews.pageView file image page image.programs.length
    require coherent "PHT bytes disagree with selected RX memory"
    return (page,pht,start,stop)
  return ⟨extentBytes watched,code,pages⟩

end ElfDenotation.InsertionContext
