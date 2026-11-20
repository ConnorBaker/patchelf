import ProjectedObservation
import InsertionContext
namespace ElfDenotation.InsertionContext
open Growth Growth.FormatSpec DirectBoundary NameOnly.RuntimeCore SectionVersions SharedDocument
def priorObserve (file : Buffer) (doc : Boundary file) (elected : Watch) : Except String Observation := do
  let image := doc.image
  let [row] := image.sections.rows.filter (watchesSection elected)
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
  let gotMemory ← mapExtent file image.programs (field got.1 .address + (gotOff - field got.1 .offset)) 8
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


private theorem map_then (x : Except ε α) (f : α → β) (g : β → Except ε γ) :
    (x.map f >>= g) = (x >>= fun y => g (f y)) := bind_map_left f x g
theorem same_page_consumer (file : Buffer) (doc : Boundary file) (elected : Watch) :
    priorObserve file doc elected = observe file doc elected := by
  simp only [priorObserve,observe,←ProjectedObservation.pageView_fusion,map_then]; rfl
end ElfDenotation.InsertionContext
