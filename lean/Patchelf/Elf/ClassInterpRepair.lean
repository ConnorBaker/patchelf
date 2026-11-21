module

public import Patchelf.Elf.ClassView

@[expose] public section
namespace Patchelf.Elf.ClassView

/-- An address-only retarget must leave every existing named section and
    independent file-backed program payload unchanged. A fitting write may
    additionally change its elected interpreter payload. -/
def View.retainInterpreterPayloads (v : View) (source out : ByteArray)
    (changedSection changedProgram : Option Nat) : Except String Unit := do
  for (other, i) in v.sections.zipIdx do
    if some i != changedSection && other.kind != 8 && other.file.bytes source != other.file.bytes out then
      throw "interpreter edit changes another ELF section"
  for (other, i) in v.segments.zipIdx do
    if some i != changedProgram && other.kind != 1 && !(other.kind == 6 && other.file == v.pht) then
      unless other.file.within source.size && other.file.bytes source == other.file.bytes out do
        throw "interpreter edit changes another program payload"

/-- Rebind the stale runtime name to the mapped nominal interpreter. The
    original duplicate and any other standalone copy retain their bytes. -/
def View.retargetInterpreter (v : View) (source : ByteArray) : Except String ByteArray := do
  let s ← v.section source ".interp"
  let #[(p,i)] := v.segments.zipIdx.filter (fun (q,_) => q.kind == 3) | throw "ambiguous interpreter segment"
  let f := v.format
  let atPh := v.pht.pos+i*f.program.size
  let row := f.field source f.program atPh
  unless s.kind == 1 && s.file == p.file && row .address != s.addr &&
      (row .physicalAddress == 0 || row .physicalAddress == row .address) &&
      (row .alignment ≤ 1 || s.addr % row .alignment == s.file.pos % row .alignment) &&
      !v.ehdr.overlaps v.pht && !v.sht.overlaps v.pht do throw "unsupported interpreter retarget"
  let mut out ← f.put source f.program atPh .address s.addr
  if row .physicalAddress != 0 then out ← f.put out f.program atPh .physicalAddress s.addr
  v.retainInterpreterPayloads source out none none
  return out

/-- Rebind a single interpreter segment which includes a prefix before its
    named interpreter section. This fitting realization retains other section
    contents and file-backed program payloads, including program-only notes.
    An overlapping read is permitted when it still yields the original bytes. -/
def View.rebindInterpreter? (v : View) (source path : ByteArray) :
    Except String (Option ByteArray) := do
  let some names := v.sections[v.names]? | return none
  let table : StringTable := ⟨names.file.bytes source⟩
  let #[(s, si)] := v.sections.zipIdx.filter (fun (s, _) =>
    table.lookup s.name == some ".interp".toUTF8) | return none
  let #[(p, pi)] := v.segments.zipIdx.filter (fun (p, _) => p.kind == 3) | return none
  if s.file.pos < p.file.pos || p.file.pos + p.file.len < s.file.pos + s.file.len ||
      s.kind != 1 || path.isEmpty || path.size ≥ s.file.len then return none
  if p.file == s.file && path.size + 1 == s.file.len then
    if let .ok out := v.setInterpreter source path then return some out
  let f := v.format
  let pb := v.pht.pos + pi * f.program.size
  let sb := v.sht.pos + si * f.sectionTable.size
  let readP := f.field source f.program pb
  if p.file == s.file && !v.segments.zipIdx.any (fun (q, i) =>
      (q.kind == 1 || q.kind == 2) && q.file.len == 0 &&
      f.field source f.program (v.pht.pos + i * f.program.size) .memorySize == 0) then return none
  let delta := s.file.pos - p.file.pos
  unless p.file.within source.size && readP .address + delta == s.addr &&
      readP .fileSize == readP .memorySize &&
      !(v.ehdr.overlaps v.pht || v.ehdr.overlaps v.sht || v.pht.overlaps v.sht ||
        v.ehdr.overlaps s.file || v.pht.overlaps s.file || v.sht.overlaps s.file) do
    throw "inconsistent interpreter binding"
  let _ ← v.interpreter source
  let mapped := v.segments.zipIdx.any fun (load, i) =>
    load.kind == 1 && load.file.pos ≤ s.file.pos &&
    s.file.pos + s.file.len ≤ load.file.pos + load.file.len &&
    f.field source f.program (v.pht.pos + i * f.program.size) .address + s.file.pos ==
      s.addr + load.file.pos
  unless mapped do throw "interpreter section lacks corresponding LOAD backing"
  let len := path.size + 1
  let out ← if p.file == s.file then v.setInterpreter source path else do
    let mut out := (path.push 0).copySlice 0 source s.file.pos len
    for (key, value) in [(Slot.offset, s.file.pos), (.address, s.addr),
        (.physicalAddress, readP .physicalAddress + delta), (.fileSize, len), (.memorySize, len)] do
      out ← f.put out f.program pb key value
    f.put out f.sectionTable sb .fileSize len
  let target ← view out
  let some segment := target.segments[pi]? | throw "missing emitted interpreter"
  let targetSection ← target.section out ".interp"
  unless targetSection.file == segment.file && f.field out f.program pb .address == targetSection.addr &&
      (← target.interpreter out) == InterpSection.visible path &&
      (← target.kernelInterpreter out) == InterpSection.visible path do
    throw "interpreter target disagrees with its section"
  v.retainInterpreterPayloads source out (some si) (some pi)
  return some out

end Patchelf.Elf.ClassView
