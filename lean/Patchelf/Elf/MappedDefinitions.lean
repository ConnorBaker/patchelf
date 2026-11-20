module

public import Patchelf.Elf.MappedVersym

@[expose] public section
namespace Patchelf.Elf.MappedDefinitions
open ClassView StoredNeeded

structure Entry where
  address : Nat
  header : Span
  pool : StringTable
  signature : Nat × Nat × Nat × Nat
  name : ByteArray

def Entry.meaning (e : Entry) := (e.signature,e.name)

/-- The live glibc definition walk consumes vd_next and the first vda_name.
    It does not follow vda_next or use vd_cnt to choose that name. -/
def atRows (v : View) (bs : ByteArray) (layers : List LoadPages)
    (rows : Array (Nat × Nat)) (poolBytes : ByteArray) : Except String (List Entry) := do
  let tags := rows.filter (·.1 == 0x6ffffffc)
  if tags.isEmpty then return []
  let #[(_,start)] := tags | throw "duplicate runtime VERDEF"
  let pool := StringTable.mk poolBytes
  let mut va := start
  let mut found := []
  for _ in [:bs.size/20+1] do
    need (va%4 == 0 && va+20 ≤ 2^32) "invalid mapped VERDEF address"
    let header ← v.runtimeOrigin (some layers) bs va 20
    let f := v.format
    let read := fun off width => f.read bs (header.pos+off) width
    need (read 0 2 == 1) "invalid mapped VERDEF revision"
    let aux := read 12 4
    need (aux%4 == 0 && va+aux+4 ≤ 2^32) "invalid mapped VERDEF auxiliary address"
    let nameWord ← v.runtimeOrigin (some layers) bs (va+aux) 4
    let some name := pool.lookup (f.read bs nameWord.pos 4) | throw "invalid mapped VERDEF name"
    found := ⟨va,header,pool,(read 0 2,read 2 2,read 4 2 &&& 0x7fff,read 8 4),name⟩ :: found
    let next := read 16 4
    if next == 0 then return found.reverse
    need (next ≥ 20 && next%4 == 0) "invalid mapped VERDEF next link"
    va := va+next
  throw "unterminated mapped VERDEF chain"

def atRole (v : View) (bs : ByteArray) (layers : List LoadPages) (origin : Nat) :
    Except String (List Entry) := do
  let (rows,_,poolBytes) ← v.mappedStringTable bs layers origin
  atRows v bs layers rows poolBytes

def roles (v : View) (bs : ByteArray) : Except String (List (List Entry)) := do
  let some layers := v.i386Pages bs | return []
  (← v.i386ProgramRoles bs layers).mapM (atRole v bs layers)

def meaning (rs : List (List Entry)) := rs.map (·.map Entry.meaning)

def check (src dst : ByteArray) : Except String Unit := do
  let before ← roles (← view src) src
  let after ← roles (← view dst) dst
  need (meaning before == meaning after) "mapped version definitions changed"

/-- Positive-sized defined symbol payloads are observations independent of their
    symbol rows. Do not repurpose an auxiliary workspace covered by any of them. -/
def symbolsClear (v : View) (bs : ByteArray) (area : Span) : Bool := Id.run do
  let f := v.format
  for s in v.sections do
    if s.kind == 2 || s.kind == 11 then
      if s.file.len%16 != 0 then return false
      for i in [:s.file.len/16] do
        let at_ := s.file.pos+i*16
        let index := f.read bs (at_+14) 2
        let typ := f.read bs (at_+12) 1 % 16
        if index > 0 && index < v.sections.size && typ != 3 && typ != 4 then
          if area.overlaps ⟨f.read bs (at_+4) 4,f.read bs (at_+8) 4⟩ then return false
  return true

/-- A local replacement auxiliary is a supported repair policy, not mandatory
    ELF placement. All actual readers and caller observations run again afterward. -/
def repair (src dst : ByteArray) : Except String ByteArray := do
  let v ← view dst
  let some layers := v.i386Pages dst | throw "VERDEF repair requires i386"
  let origins ← v.i386ProgramRoles dst layers
  let before ← roles (← view src) src
  let after ← origins.mapM (atRole v dst layers)
  if meaning before == meaning after then return dst
  need (before.length == after.length) "different runtime VERDEF roles"
  let excluded ← MappedVersym.phaseExclusions v dst layers origins
  let mut writes : Words := []
  for (old,new) in before.zip after do
    need (old.length == new.length) "different runtime VERDEF chain length"
    for (a,b) in old.zip new do
      need (a.signature == b.signature) "mapped version definition header changed"
      if a.name == b.name then continue
      let localVA := b.address+20
      let auxiliary ← v.runtimeOrigin (some layers) dst localVA 4
      let pointer : Span := ⟨b.header.pos+12,4⟩
      let site : Site := ⟨true,auxiliary,b.pool,b.pool⟩
      let some code := site.choose (a.name,a.name) | throw "retained VERDEF name unavailable"
      let safe := fun (word : Span) (addr : Nat) =>
        let owner := v.sections.find? fun s => s.kind == 0x6ffffffd &&
          s.file.pos ≤ b.header.pos && b.header.pos+20 ≤ s.file.pos+s.file.len &&
          s.file.pos ≤ word.pos && word.pos+word.len ≤ s.file.pos+s.file.len
        v.exclusive word owner && !v.ehdr.overlaps word && !v.sht.overlaps word &&
          !v.pht.overlaps word && symbolsClear v dst ⟨addr,word.len⟩ &&
          excluded.all (fun area => !area.overlaps ⟨addr,word.len⟩)
      let data := encode v.format 4 code
      let offset := encode v.format 4 20
      let sameData := auxiliary.bytes dst == data
      let sameOffset := pointer.bytes dst == offset
      need (b.address+24 ≤ 2^32 && (sameOffset || safe pointer (b.address+12)) &&
        (sameData || safe auxiliary localVA)) "VERDEF repair workspace is observed or unstable"
      if !sameData then writes := writes ++ [(auxiliary,data)]
      if !sameOffset then writes := writes ++ [(pointer,offset)]
  let target := emit dst writes
  check src target
  return target

end Patchelf.Elf.MappedDefinitions
