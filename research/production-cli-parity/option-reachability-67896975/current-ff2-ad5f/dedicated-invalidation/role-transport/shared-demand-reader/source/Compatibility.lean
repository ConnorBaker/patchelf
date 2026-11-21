import Patchelf.Elf.MappedRequirements
open Patchelf Elf ClassView StoredNeeded MappedRequirements
namespace OriginalReader
def auxiliaryValues (v : View) (bs : ByteArray) (layers : List LoadPages)
    (pool : StringTable) (va n : Nat) : Except String (List (Nat × Auxiliary) × List Span) := do
  let (_,as,rs) ← forIn [:n] (va,[],[]) fun i (va,as,rs) => do
    need (va%4 == 0 && va+16 ≤ 256^v.format.word) "invalid mapped VERNEED auxiliary address"
    let raw ← v.runtimeBytes (some layers) bs va 16
    let (a,next) ← StoredNeeded.auxiliaryAt v.format ⟨true,⟨0,4⟩,pool,pool⟩ raw (n-1-i == 0)
    return .yield (va+next,a::as,⟨va,16⟩::rs)
  return (as.reverse,rs.reverse)

/-- Follow each virtual record and its real backing, including split records.
Parent termination follows vn_next; auxiliary count/next agreement is shared
with the existing traced section reader. -/
def readDemandChain (v : View) (bs : ByteArray) (layers : List LoadPages)
    (pool : StringTable) (start : Nat) : Except String (List DemandEntry) := do
  let mut va := start
  let mut pending := []
  for _ in [:bs.size/16+1] do
    need (va%4 == 0 && va+16 ≤ 256^v.format.word) "invalid mapped VERNEED address"
    let raw ← v.runtimeBytes (some layers) bs va 16
    let code := v.format.read raw 4 4
    let some name := pool.lookup code | throw "invalid mapped VERNEED provider"
    let off := v.format.read raw 8 4
    let (rev,count) ← StoredNeeded.descriptor v.format (raw.extract 0 4) off bs.size
    let (aux,reads) ← auxiliaryValues v bs layers pool (va+off) count
    pending := ⟨va,code,name,(rev,aux),⟨va,16⟩::reads⟩ :: pending
    let next := v.format.read raw 12 4
    if next == 0 then return pending.reverse
    need (next ≥ 16 && next%4 == 0) "invalid mapped VERNEED next link"
    va := va+next
  throw "unterminated mapped VERNEED chain"

/-- The mutation adapter keeps its former contiguous-origin policy. The
semantic reader above is also usable when no such writable site exists. -/
def readChain (v : View) (bs : ByteArray) (layers : List LoadPages)
    (pool : StringTable) (start : Nat) : Except String (List Entry) := do
  let entries ← readDemandChain v bs layers pool start
  entries.mapM fun entry => do
    let header ← v.runtimeOrigin (some layers) bs entry.address 16
    need (entry.occurrences.2.length ≤ (bs.size-header.pos)/16) "invalid version auxiliary descriptor"
    for slice in entry.reads do
      need (entry.address ≤ slice.pos &&
        (v.runtimeOrigin (some layers) bs slice.pos slice.len).toOption ==
          some ⟨header.pos+(slice.pos-entry.address),slice.len⟩)
        "unsupported mapped VERNEED auxiliary backing"
    return ⟨⟨true,⟨header.pos+4,4⟩,pool,pool⟩,entry.provider,entry.reads,entry.requirement⟩

theorem auxEq : auxiliaryValues = MappedRequirements.auxiliaryValues := rfl
theorem demandEq : readDemandChain = MappedRequirements.readDemandChain := rfl
theorem siteEq : readChain = MappedRequirements.readChain := rfl
#print axioms auxEq
#print axioms demandEq
#print axioms siteEq
end OriginalReader
