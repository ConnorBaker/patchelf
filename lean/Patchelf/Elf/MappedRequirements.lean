module

public import Patchelf.Elf.VersionReference
public import Patchelf.Elf.MappedDefinitions
public import Patchelf.Elf.ClassObjects

@[expose] public section
namespace Patchelf.Elf.MappedRequirements
open ClassView StoredNeeded

structure Entry where
  site : Site
  provider : ByteArray
  reads : List Span
  requirement : Nat × List Auxiliary

/-- Read semantics does not require a contiguous physical write site. -/
structure DemandEntryOf (α : Type) where
  address : Nat
  providerIndex : Nat
  provider : ByteArray
  requirement : Nat × List α
  reads : List Span

abbrev DemandEntry := DemandEntryOf Auxiliary

def auxiliaryValuesWith (observe : Nat → Auxiliary → α) (v : View) (bs : ByteArray) (layers : List LoadPages)
    (pool : StringTable) (va n : Nat) : Except String (List α × List Span) := do
  let (_,as,rs) ← forIn [:n] (va,[],[]) fun i (va,as,rs) => do
    need (va%4 == 0 && va+16 ≤ 256^v.format.word) "invalid mapped VERNEED auxiliary address"
    let raw ← v.runtimeBytes (some layers) bs va 16
    let (a,next) ← StoredNeeded.auxiliaryWith observe v.format ⟨true,⟨0,4⟩,pool,pool⟩ raw (n-1-i == 0)
    return .yield (va+next,a::as,⟨va,16⟩::rs)
  return (as.reverse,rs.reverse)

abbrev auxiliaryValues := @auxiliaryValuesWith Auxiliary (fun _ a => a)

/-- Follow each virtual record and its real backing, including split records.
Parent termination follows vn_next; auxiliary count/next agreement is shared
with the existing traced section reader. -/
def readDemandChainWith (observe : Nat → Auxiliary → α) (v : View) (bs : ByteArray) (layers : List LoadPages)
    (pool : StringTable) (start : Nat) : Except String (List (DemandEntryOf α)) := do
  let mut va := start
  let mut pending := []
  for _ in [:bs.size/16+1] do
    need (va%4 == 0 && va+16 ≤ 256^v.format.word) "invalid mapped VERNEED address"
    let raw ← v.runtimeBytes (some layers) bs va 16
    let code := v.format.read raw 4 4
    let some name := pool.lookup code | throw "invalid mapped VERNEED provider"
    let off := v.format.read raw 8 4
    let (rev,count) ← StoredNeeded.descriptor v.format (raw.extract 0 4) off bs.size
    let (aux,reads) ← auxiliaryValuesWith observe v bs layers pool (va+off) count
    pending := ⟨va,code,name,(rev,aux),⟨va,16⟩::reads⟩ :: pending
    let next := v.format.read raw 12 4
    if next == 0 then return pending.reverse
    need (next ≥ 16 && next%4 == 0) "invalid mapped VERNEED next link"
    va := va+next
  throw "unterminated mapped VERNEED chain"

abbrev readDemandChain := @readDemandChainWith Auxiliary (fun _ a => a)

/-- The mutation adapter keeps its former contiguous-origin policy. The
semantic reader above is also usable when no such writable site exists. -/
def readChain (v : View) (bs : ByteArray) (layers : List LoadPages)
    (pool : StringTable) (start : Nat) : Except String (List Entry) := do
  let entries ← readDemandChain v bs layers pool start
  entries.mapM fun entry => do
    let header ← v.runtimeOrigin (some layers) bs entry.address 16
    need (entry.requirement.2.length ≤ (bs.size-header.pos)/16) "invalid version auxiliary descriptor"
    for slice in entry.reads do
      need (entry.address ≤ slice.pos &&
        (v.runtimeOrigin (some layers) bs slice.pos slice.len).toOption ==
          some ⟨header.pos+(slice.pos-entry.address),slice.len⟩)
        "unsupported mapped VERNEED auxiliary backing"
    return ⟨⟨true,⟨header.pos+4,4⟩,pool,pool⟩,entry.provider,entry.reads,entry.requirement⟩

def demandRowsWith (observe : Nat → Auxiliary → α) (v : View) (bs : ByteArray) (layers : List LoadPages)
    (rows : Array (Nat × Nat)) (pool : ByteArray) : Except String (List (DemandEntryOf α)) := do
  let tags := rows.filter (·.1 == 0x6ffffffe)
  if tags.isEmpty then return []
  let #[(_,start)] := tags | throw "duplicate runtime VERNEED"
  readDemandChainWith observe v bs layers ⟨pool⟩ start

abbrev demandRows := @demandRowsWith Auxiliary (fun _ a => a)

def atRows (v : View) (bs : ByteArray) (layers : List LoadPages) (rows : Array (Nat × Nat))
    (pool : ByteArray) : Except String (List Entry) := do
  let tags := rows.filter (·.1 == 0x6ffffffe)
  if tags.isEmpty then return []
  let #[(_,start)] := tags | throw "duplicate runtime VERNEED"
  readChain v bs layers ⟨pool⟩ start

def atRole (v : View) (bs : ByteArray) (layers : List LoadPages) (origin : Nat) := do
  let (rows,_,pool) ← v.mappedStringTable bs layers origin
  atRows v bs layers rows pool

def meaning (roles : List (List Entry)) (pairs : List Names) :=
  roles.map fun entries => entries.map fun e =>
    (StoredNeeded.rename pairs e.provider,e.requirement)

structure Role where
  origin : Nat
  dynamic : Nat × Array (Nat × Nat)
  pool : Nat × ByteArray
  strings : Array (Nat × ByteArray)
  requirements : List Entry
  symbols : MappedVersym.Role
  definitions : List MappedDefinitions.Entry

def readRole (v : View) (bs : ByteArray) (layers : List LoadPages) (origin : Nat) : Except String Role := do
  let (dyn,rows) ← v.mappedDynamic bs layers origin
  let pool ← v.mappedPool bs layers rows
  return ⟨origin,(dyn,rows),pool,← refStrings pool.2 rows,← atRows v bs layers rows pool.2,
    ← MappedVersym.observeRows v bs layers dyn rows pool.2, ← MappedDefinitions.atRows v bs layers rows pool.2⟩

structure Source where
  view : View
  layers : List LoadPages
  linked : Array (Nat × ByteArray)
  roles : List Role
  objects : List ObjectLocation
  objectData : List ObjectValue

def elect (bs : ByteArray) : Except String (Option Source) := do
  let v ← view bs
  let some layers := v.i386Pages bs | return none
  let objects ← objectLocations v bs
  return some ⟨v,layers,← v.dynamicStrings bs,← (← v.i386ProgramRoles bs layers).mapM (readRole v bs layers),
    objects,← objectValues v bs layers objects⟩

def Source.names (s : Source) := s.linked :: s.roles.map (·.strings)

def Source.dependencies (s : Source) :=
  s.names.flatMap fun rows => rows.toList.filterMap fun (t,n) => if t == 1 then some n else none

def Source.meaning (s : Source) (pairs : List Names) :=
  (s.objectData,s.names.map (Array.map fun (tag,name) => (tag,if tag == 1 then StoredNeeded.rename pairs name else name)),
   MappedRequirements.meaning (s.roles.map (·.requirements)) pairs,
   MappedDefinitions.meaning (s.roles.map (·.definitions)), s.roles.map (·.symbols.exports),
   s.roles.map fun r => r.symbols.table?.map (VersionReference.bindings s.view.format
     (r.requirements.map fun e => (e.provider,e.requirement.2)) pairs (!(r.dynamic.2.any (·.1 == 0x6ffffffc)))))

def checkElected (source : Option Source) (dst : ByteArray) (pairs : List Names) : Except String Unit := do
  let some before := source | return
  let some after ← elect dst | throw "missing target i386 roles"
  need (before.meaning pairs == after.meaning []) "mapped dependency or GNU version meaning changed"

def acceptsChain (v : View) (source : ByteArray) (layers : List LoadPages) (pool : ByteArray)
    (expected : List (List (ByteArray × Nat × List Auxiliary))) (pos addr : Nat) :
    Option (List Span) := do
  guard ((v.runtimeOrigin (some layers) source addr 16).toOption == some ⟨pos,16⟩)
  let entries ← (readChain v source layers ⟨pool⟩ addr).toOption
  guard (meaning [entries] [] == expected)
  return entries.flatMap (·.reads)

/-- If the original record is shared, elect a stable interpretation of the
    requested chain. Record offsets and padding are placement choices. -/
def separateChains (v : View) (dst : ByteArray) (layers : List LoadPages)
    (origins : List Nat) (original : List (List Entry)) (pairs : List Names) : Except String ByteArray := do
  let f := v.format
  let mut out := dst
  for (origin,before) in origins.zip original do
    let current ← atRole v out layers origin
    if meaning [before] pairs == meaning [current] [] then continue
    let (dyn,rows) ← v.mappedDynamic dst layers origin
    let some i := rows.findIdx? (fun r => r.1 == 0x6ffffffe) | throw "missing mapped GNU version pointer"
    let (_,pool) ← v.mappedPool out layers rows
    let ptrVA := f.dynamic.locate .value (dyn+i*f.dynamic.size)
    let ptr ← v.runtimeOrigin (some layers) out ptrVA.pos ptrVA.len
    let expected := meaning [before] pairs
    let source := out
    out ← MappedVersym.storedPointer source v layers origins ptr 4 (some 1)
      (acceptsChain v source layers pool expected)
  return out

/-- Complete a candidate by retargeting the individually elected 32-bit
    provider words. Full checked callers reopen every role after the writes. -/
def repair (src dst : ByteArray) (source : Source) (pairs : List Names) : Except String ByteArray := do
  let v ← view dst
  let some layers := v.i386Pages dst | throw "mapped VERNEED repair requires i386"
  let origins ← v.i386ProgramRoles dst layers
  let before := source.roles.map (·.requirements)
  let after ← origins.mapM (atRole v dst layers)
  need (before.length == after.length) "different runtime GNU version roles"
  let mut writes : Words := []
  for (old,new) in before.zip after do
    need (old.length == new.length) "different runtime VERNEED chain length"
    for (a,b) in old.zip new do
      need (a.requirement == b.requirement) "mapped version auxiliaries changed"
      let wanted := StoredNeeded.rename pairs a.provider
      if wanted == b.provider then continue
      let s := b.site.word
      let some code := b.site.choose (wanted,wanted) | throw "replacement unavailable in mapped version pool"
      writes := (s,encode v.format 4 code) :: writes
  let direct := emit dst writes
  let notes ← roleNotes src
  let allowed := writes.all fun (s,_) => MappedVersym.pointerAllowed v origins s
  let observed := do
    let seen ← view direct
    let some pages := seen.i386Pages direct | throw "missing i386 object mappings"
    objectValues seen direct pages (← objectLocations seen direct)
  let retainsObjects := observed.toOption == some source.objectData
  let result ← if allowed && retainsObjects && (roleNotes direct).toOption == some notes then pure direct
    else separateChains v dst layers origins before pairs
  let result ← MappedDefinitions.repair (source.roles.map (·.definitions)) result
  if (checkElected (some source) result pairs).isOk then return result
  MappedVersym.restore (source.roles.map (·.symbols.table?)) result

end Patchelf.Elf.MappedRequirements
