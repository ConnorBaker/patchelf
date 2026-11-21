import ParentTransport
open Patchelf Elf ClassView MappedRequirements VersionSupport.PoolRecords
namespace Fields.VersionGrowth
def materialize (size : Nat) (pages : List LoadPages) (pool : StringTable)
    (e : DemandEntry) : Except String MappedRequirements.Entry := do
  let origin (addr len : Nat) : Except String Span := do
    let some off := pageOrigin pages ⟨addr,len⟩ | throw "no single runtime file origin"
    need (off+len≤size) "runtime file extent exceeds file size"
    return ⟨off,len⟩
  let header ← origin e.address 16
  need (e.occurrences.2.length ≤ (size-header.pos)/16) "invalid version auxiliary descriptor"
  for s in e.reads do
    need (e.address ≤ s.pos && (origin s.pos s.len).toOption == some ⟨header.pos+(s.pos-e.address),s.len⟩)
      "unsupported mapped VERNEED auxiliary backing"
  return ⟨⟨true,⟨header.pos+4,4⟩,pool,pool⟩,e.provider,e.reads,e.requirement⟩

theorem acquired (v : View) (bs : ByteArray) (pages : List LoadPages) (pool : StringTable)
    (h : readDemandChain v bs pages pool base=.ok entries) :
    readChain v bs pages pool base=entries.mapM (materialize bs.size pages pool) := by
  unfold readChain
  rw [h]
  rfl


end Fields.VersionGrowth
