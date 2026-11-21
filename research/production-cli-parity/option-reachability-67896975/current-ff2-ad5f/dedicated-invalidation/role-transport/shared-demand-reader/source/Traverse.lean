import Patchelf.Elf.MappedRequirements
open Patchelf Elf ClassView StoredNeeded
namespace Patchelf.Elf.MappedRequirements.Trial
def auxiliaryWith (f : Format) (read : Nat → Except String ByteArray)
    (pool : StringTable) (va n : Nat) : Except String (List (Nat × Auxiliary) × List Span) := do
  let (_,as,rs) ← forIn [:n] (va,[],[]) fun i (va,as,rs) => do
    need (va%4 == 0 && va+16 ≤ 256^f.word) "invalid mapped VERNEED auxiliary address"
    let raw ← read va
    let (a,next) ← StoredNeeded.auxiliaryAt f ⟨true,⟨0,4⟩,pool,pool⟩ raw (n-1-i == 0)
    return .yield (va+next,a::as,⟨va,16⟩::rs)
  return (as.reverse,rs.reverse)

/-- Follow each virtual record and its real backing, including split records.
Parent termination follows vn_next; auxiliary count/next agreement is shared
with the existing traced section reader. -/
def demandWith (f : Format) (size : Nat) (read : Nat → Except String ByteArray)
    (pool : StringTable) (start : Nat) : Except String (List DemandEntry) := do
  let mut va := start
  let mut pending := []
  for _ in [:size/16+1] do
    need (va%4 == 0 && va+16 ≤ 256^f.word) "invalid mapped VERNEED address"
    let raw ← read va
    let code := f.read raw 4 4
    let some name := pool.lookup code | throw "invalid mapped VERNEED provider"
    let off := f.read raw 8 4
    let (rev,count) ← StoredNeeded.descriptor f (raw.extract 0 4) off size
    let (aux,reads) ← auxiliaryWith f read pool (va+off) count
    pending := ⟨va,code,name,(rev,aux),⟨va,16⟩::reads⟩ :: pending
    let next := f.read raw 12 4
    if next == 0 then return pending.reverse
    need (next ≥ 16 && next%4 == 0) "invalid mapped VERNEED next link"
    va := va+next
  throw "unterminated mapped VERNEED chain"

def materialize (size : Nat) (origin : Nat → Nat → Except String Span) (pool : StringTable)
    (entry : DemandEntry) : Except String Entry := do
  let header ← origin entry.address 16
  need (entry.occurrences.2.length ≤ (size-header.pos)/16) "invalid version auxiliary descriptor"
  for slice in entry.reads do
    need (entry.address ≤ slice.pos &&
      (origin slice.pos slice.len).toOption ==
        some ⟨header.pos+(slice.pos-entry.address),slice.len⟩)
      "unsupported mapped VERNEED auxiliary backing"
  return ⟨⟨true,⟨header.pos+4,4⟩,pool,pool⟩,entry.provider,entry.reads,entry.requirement⟩

theorem chain_eq : readChain v bs ls pool base = (do let xs ← readDemandChain v bs ls pool base; xs.mapM (materialize bs.size (v.runtimeOrigin (some ls) bs) pool)) := rfl
theorem sameAux : @auxiliaryValues v bs ls = auxiliaryWith v.format (fun va => v.runtimeBytes (some ls) bs va 16) := rfl
theorem sameChain : @readDemandChain v bs ls = demandWith v.format bs.size (fun va => v.runtimeBytes (some ls) bs va 16) := rfl
end Patchelf.Elf.MappedRequirements.Trial
