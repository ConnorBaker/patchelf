module

public import Patchelf.Elf.MappedVersym

@[expose] public section
namespace Patchelf.Elf.MappedRequirements
open ClassView StoredNeeded

structure Entry where
  site : Site
  provider : ByteArray
  stop : Nat
  requirement : Nat × List Auxiliary

/-- Read each GNU requirement selected by the active runtime table. Glibc
    follows vn_next through its zero terminator even when DT_VERNEEDNUM is zero.
    Auxiliary records use the checked count/next agreement of requirement. -/
def atRole (v : View) (bs : ByteArray) (layers : List LoadPages) (origin : Nat) :
    Except String (List Entry) := do
  let (rows,_,poolBytes) ← v.mappedStringTable bs layers origin
  let tags := rows.filter (·.1 == 0x6ffffffe)
  if tags.isEmpty then return []
  let #[(_,start)] := tags | throw "duplicate runtime VERNEED"
  let pool := StringTable.mk poolBytes
  let mut va := start
  let mut pending := []
  for _ in [:bs.size/16+1] do
    need (va % 4 == 0 && va+16 ≤ 2^32) "invalid mapped VERNEED address"
    let header ← v.runtimeOrigin (some layers) bs va 16
    let pos := header.pos
    let site : Site := ⟨true,⟨pos+4,4⟩,pool,pool⟩
    let some name := pool.lookup (v.format.read bs (pos+4) 4) | throw "invalid mapped VERNEED provider"
    let (req,reads) ← (StoredNeeded.requirement v.format ⟨pos,bs.size-pos⟩ site).run bs
    for slice in reads do
      need (slice.pos ≥ pos &&
        (v.runtimeOrigin (some layers) bs (va+(slice.pos-pos)) slice.len).toOption == some slice)
        "unsupported mapped VERNEED auxiliary backing"
    let stop := reads.foldl (fun last r => max last (r.pos+r.len)) (pos+16)
    pending := ⟨site,name,stop,req⟩ :: pending
    let next := v.format.read bs (pos+12) 4
    if next == 0 then return pending.reverse
    need (next ≥ 16 && next%4 == 0) "invalid mapped VERNEED next link"
    va := va+next
  throw "unterminated mapped VERNEED chain"

def roles (v : View) (bs : ByteArray) : Except String (List (List Entry)) := do
  let some layers := v.i386Pages bs | return []
  (← v.i386ProgramRoles bs layers).mapM (atRole v bs layers)

def meaning (roles : List (List Entry)) (pairs : List Names) :=
  roles.map fun entries => entries.map fun e =>
    ((pairs.reverse.lookup e.provider).getD e.provider, e.requirement)

def check (src dst : ByteArray) (pairs : List Names) : Except String Unit := do
  let v ← view src
  let u ← view dst
  let before ← roles v src
  let after ← roles u dst
  let sourceVersions ← MappedVersym.roles v src
  let targetVersions ← MappedVersym.roles u dst
  need (sourceVersions.map (·.map MappedVersym.Table.meaning) ==
    targetVersions.map (·.map MappedVersym.Table.meaning)) "versioned dynamic symbol bindings changed"
  need (meaning before pairs == meaning after []) "mapped GNU provider or auxiliary requirements differ"

/-- Repoint the complete original relative chain when another registered reader
    requires the bytes of its provider word. The alternative changes only an
    elected pointer and requires the entire desired chain to exist already. -/
def separateChains (v : View) (dst direct : ByteArray) (layers : List LoadPages)
    (origins : List Nat) (original : List (List Entry)) (pairs : List Names) : Except String ByteArray := do
  let f := v.format
  let mut out := dst
  for (origin,before) in origins.zip original do
    let current ← atRole v out layers origin
    if meaning [before] pairs == meaning [current] [] then continue
    let (dyn,rows) ← v.mappedDynamic dst layers origin
    let some i := rows.findIdx? (fun r => r.1 == 0x6ffffffe) | throw "missing mapped GNU version pointer"
    let some (_,address) := rows[i]? | throw "missing mapped GNU version address"
    let old ← atRole v dst layers origin
    let some first := old.head? | throw "missing mapped GNU version record"
    let start := first.site.word.pos-4
    let stop := old.foldl (fun last e => max last e.stop) start
    let extent : Span := ⟨start,stop-start⟩
    let ptrVA := f.dynamic.locate .value (dyn+i*f.dynamic.size)
    let ptr ← v.runtimeOrigin (some layers) out ptrVA.pos ptrVA.len
    need ((← v.runtimeOrigin (some layers) dst address extent.len) == extent)
      "discontiguous mapped GNU version chain"
    out ← MappedVersym.separate out v layers origins ptr (extent.bytes direct) 4
  return out

/-- Complete a candidate by retargeting the individually elected 32-bit
    provider words. Full checked callers reopen every role after the writes. -/
def repair (src dst : ByteArray) (pairs : List Names) : Except String ByteArray := do
  let v ← view dst
  let some layers := v.i386Pages dst | throw "mapped VERNEED repair requires i386"
  let origins ← v.i386ProgramRoles dst layers
  let before ← roles (← view src) src
  let after ← origins.mapM (atRole v dst layers)
  need (before.length == after.length) "different runtime GNU version roles"
  let mut writes : Words := []
  for (old,new) in before.zip after do
    need (old.length == new.length) "different runtime VERNEED chain length"
    for (a,b) in old.zip new do
      need (a.requirement == b.requirement) "mapped version auxiliaries changed"
      let wanted := (pairs.reverse.lookup a.provider).getD a.provider
      if wanted == b.provider then continue
      let s := b.site.word
      let some code := b.site.choose (wanted,wanted) | throw "replacement unavailable in mapped version pool"
      writes := (s,encode v.format 4 code) :: writes
  let direct := emit dst writes
  let notes ← roleNotes src
  let allowed := writes.all fun (s,_) => v.exclusive s && !v.ehdr.overlaps s && !v.sht.overlaps s &&
    !v.pht.overlaps s && origins.all (fun p => !(Span.mk p v.pht.len).overlaps s)
  let result ← if allowed && (roleNotes direct).toOption == some notes then pure direct
    else separateChains v dst direct layers origins before pairs
  MappedVersym.restore src result

end Patchelf.Elf.MappedRequirements
