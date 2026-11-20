import Patchelf.Elf.PoolGrowth
open Patchelf.Elf
namespace FixedOrigin

/-- Both declarations carry a file-backed sequence of ELF notes. GNU_PROPERTY
    restricts how its consumer interprets that sequence. Keep the original type. -/
def notes (p : ProgramHeader) := p.type == Layout.PhType.PT_NOTE || p.type.raw == 0x6474e553

/-- Make room for the extra program row at the original table. Sections sharing
    an eclipsed NOTE owner must retain their relative positions in the moved group. -/
def originalTable (e edited : ElfFile) : Except String ByteArray := do
  let #[phdr] := e.phdrs.filter (·.type == Layout.PhType.PT_PHDR) | throw "missing original PHDR"
  if phdr.offset != e.header.phoff || phdr.filesz.val != e.phdrs.size*Layout.phdrSize ||
      phdr.memsz != phdr.filesz || phdr.paddr.val != phdr.vaddr.val then throw "separate PHDR"
  let start := phdr.offset.val
  let size := (e.phdrs.size+1)*Layout.phdrSize
  let stop := start+size
  let collides := fun (p n : Nat) => n != 0 && p < stop && start < p+n
  let noteOwners := e.phdrs.filter fun p =>
    notes p && collides p.offset.val p.filesz.val
  let owns := fun (p : ProgramHeader) (s : Section) => s.encodedSize != 0 &&
    p.offset.val ≤ s.offset.val && s.offset.val+s.encodedSize ≤ p.offset.val+p.filesz.val
  for (sec,i) in e.sections.zipIdx do
    let hits := collides sec.offset.val sec.encodedSize
    let movedByNotes := noteOwners.any (owns · sec)
    if hits || movedByNotes then
      if some i == e.interpIdx then
        let #[interp] := e.phdrs.filter (·.type == Layout.PhType.PT_INTERP)
          | throw "ambiguous interpreter"
        unless interp.offset == sec.offset && interp.vaddr == sec.addr &&
            interp.paddr.val == interp.vaddr.val && interp.filesz.val == sec.encodedSize do throw "unbound interpreter"
      else unless sec.type == Layout.ShType.SHT_NOTE && movedByNotes do
        throw "expanded table overlaps an unsupported section"
      for p in e.phdrs do
        if p.filesz.val != 0 && p.offset.val < sec.offset.val+sec.encodedSize &&
            sec.offset.val < p.offset.val+p.filesz.val && p.type != Layout.PhType.PT_LOAD then
          unless (some i == e.interpIdx && p.type == Layout.PhType.PT_INTERP) ||
              (notes p && owns p sec && p.paddr.val == p.vaddr.val &&
                p.vaddr.val + sec.offset.val == sec.addr.val + p.offset.val) do
            throw "additional program owner of a moved section"
  unless e.phdrs.any (fun p => p.type == Layout.PhType.PT_LOAD && p.flags &&& 4 != 0 &&
      p.offset.val ≤ start && stop ≤ p.offset.val+p.filesz.val &&
      p.vaddr.val + start == phdr.vaddr.val + p.offset.val) do
    throw "expanded source table lacks original readable backing"
  let growth := edited.sections.mapIdx fun i s =>
    e.dynstrIdx == some i || collides s.offset.val s.encodedSize || noteOwners.any (owns · s)
  let input := syncDtStrszInFile edited
  let grown := growEOFWith none input (some growth) true
  if grown.phdrs.size != e.phdrs.size+1 then throw "expected one extra LOAD"
  for (sec,i) in e.sections.zipIdx do
    unless growth[i]?.getD false do
      let some target := grown.sections[i]? | throw "missing retained section"
      unless target.offset == sec.offset && target.addr == sec.addr do
        throw "additional moved section"
  let table := retargetPtPhdr grown.phdrs start phdr.vaddr.val size
  let table ← table.mapM fun p => do
    if !notes p || !(e.sections.zipIdx.any fun (s,i) => owns p s && growth[i]?.getD false) then return p
    let some (_,i) := e.sections.zipIdx.find? (fun (s,_) => owns p s && s.offset == p.offset)
      | throw "missing NOTE start"
    let some first := grown.sections[i]? | throw "missing new NOTE"
    for (old,i) in e.sections.zipIdx do
      if owns p old then
        let some newSec := grown.sections[i]? | throw "missing NOTE section"
        if first.offset.val + (old.offset.val-p.offset.val) != newSec.offset.val ||
          first.addr.val + (old.offset.val-p.offset.val) != newSec.addr.val then throw "NOTE layout differs"
    return {p with offset := first.offset, vaddr := first.addr, paddr := ⟨first.addr.val⟩}
  let backed := {grown with header := {grown.header with phoff := e.header.phoff}, phdrs := table}
  let synced := syncDtAddrTagsInFile backed (placedAddress e backed)
  return encodeBody (RelocateSymbols.apply input synced)

/-- Re-open and compare every ordered file-backed interpreter, NOTE and EH frame
    program view, including padding and the original program flags. -/
def programPayloads (src : ByteArray) (e : ElfFile) :
    Except String (Array (UInt32 × UInt32 × ByteArray)) := do
  let mut values := #[]
  for p in e.phdrs do
    if notes p || p.type == Layout.PhType.PT_INTERP ||
        p.type == Layout.PhType.PT_GNU_EH_FRAME then
      let stop := p.offset.val + p.filesz.val
      if stop > src.size then throw "unbacked program payload"
      values := values.push (p.type.raw,p.flags,src.extract p.offset.val stop)
  return values

end FixedOrigin
