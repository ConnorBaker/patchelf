import Patchelf.CLI.Flags

open Patchelf Elf ClassView CLI Encoder MappedPathSet
namespace EntryObservation

/-- Decode the registered five-instruction entry, its exact byte load,
    and the bit selected by the executed UBFX immediate. -/
def sample (b : ByteArray) : Except String (Nat × Nat × Nat) := do
  let v ← view b
  let f := v.format
  need (f.wide && !f.msb && f.field b f.header 0 .machine == 183) "expected AArch64 ELF64"
  let (ls,_) ← InitialLoadTail.activation v b .linuxMain
  let pc := f.field b f.header 0 .entry
  let code ← v.runtimeBytes (some ls) b pc 20
  let load := f.read code 4 4
  let ins := f.read code 8 4
  let bit := (ins >>> 16) &&& 63
  need (f.read code 0 4 == 0x90000001 && load &&& 0xffc003ff == 0x39400020 &&
    bit < 8 && ins == 0x53000000 ||| (bit <<< 16) ||| (bit <<< 10) &&
    f.read code 12 4 == 0xd2800ba8 && f.read code 16 4 == 0xd4000001) "different registered entry"
  let addr := pc/4096*4096 + ((load >>> 10) &&& 4095)
  return (bit,addr,f.read (← v.runtimeBytes (some ls) b addr 1) 0 1)

def exitBit (b : ByteArray) : Except String Nat := do
  let (bit,_,value) ← sample b
  return (value >>> bit) &&& 1

/-- Compute the material interpretations at the elected source address. On the
    separate layout use the encoder's own write algebra on a single byte. -/
def forecast (src raw : ByteArray) : Except String (Nat × Nat × Nat × Nat) := do
  let (bit,addr,original) ← sample src
  let p ← (parse src).mapError parseErrorMessage
  let e := p.elf
  let some rows := e.dynamic | throw "no declared DYNAMIC"
  let some ds := e.dynstr | throw "no linked pool"
  let some pool := e.dynstrIdx.bind (e.sections[·]?) | throw "no pool section"
  let some source ← pathNameSource src | throw "no name sources"
  let #[(old,i)] := rows.zipIdx.filter (fun (r,_) => r.tag == .rpath || r.tag == .runpath)
    | throw "expected singleton path"
  let start := old.value.toNat
  let some name := ds.lookup start | throw "path index"
  need (raw.size < name.size && (ds.findOffsetOf raw).isNone && !raw.data.contains 0 &&
    pool.addr.val ≤ addr && addr < pool.addr.val+pool.encodedSize) "outside fitted family"
  let rel := addr-pool.addr.val
  let originalFile := pool.offset.val+rel
  need (!e.sections.any (·.type == Layout.ShType.SHT_GNU_VERDEF)) "definition-sensitive fitting slot"
  let validated ← (Adapter.ofElfFile e).mapError reprStr
  let some ((lo,hi),none) := exclusiveSlotAt? src e validated old none (some raw) | throw "no original ordinary fitting slot"
  need (lo == start && hi == start+name.size && raw.size ≤ hi-lo) "different fitting range"
  let fittedRange := rewritePathRange ds.bytes lo hi raw
  let some fitted := fittedRange[rel]? | throw "fitted byte missing"
  let edit := dynamicTableImage e (rows.set! i ⟨.runpath,ds.bytes.size.toUInt64⟩)
    (some (ds.appendPathBytes raw).toTable)
  let page := source.worlds.foldl (fun n w => max n w.1) 0
  let mask := edit.sections.mapIdx fun n _ => some n == e.dynstrIdx
  let plan := prepLayoutForEncodeWith (some page) (syncDtStrszInFile edit) (some mask)
    (fun t => syncDtAddrTagsInFile t (placedAddress e t)) true
  let #[load] := plan.phdrs.filter (fun ph => ph.type == Layout.PhType.PT_LOAD &&
    ph.vaddr.val ≤ addr && addr < ph.vaddr.val+ph.filesz.val) | throw "ambiguous moved cursor"
  let pos := load.offset.val + (addr-load.vaddr.val)
  let moveByte := encodingWrites plan (fun prev at_ bytes =>
    if at_ ≤ pos then (bytes[pos-at_]?).getD prev else prev) 0
  need (originalFile == pos && src[originalFile]? == some original.toUInt8 &&
    (FileTrailer.split src e).body.size > pos) "mapping moved or trailer read"
  return (bit,original,fitted.toNat,moveByte.toNat)

end EntryObservation
