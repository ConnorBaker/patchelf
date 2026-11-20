module

public import Patchelf.Elf.MappedVersym

@[expose] public section
namespace Patchelf.Elf.MappedRequirements
open ClassView StoredNeeded

structure Entry where
  site : Site
  provider : ByteArray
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
    pending := ⟨site,name,req⟩ :: pending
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
      need (v.exclusive s && !v.ehdr.overlaps s && !v.sht.overlaps s &&
        !v.pht.overlaps s && origins.all (fun p => !(Span.mk p v.pht.len).overlaps s))
        "mapped version provider word overlaps another file owner"
      let some code := b.site.choose (wanted,wanted) | throw "replacement unavailable in mapped version pool"
      writes := (s,encode v.format 4 code) :: writes
  MappedVersym.restore src (emit dst writes)

end Patchelf.Elf.MappedRequirements
