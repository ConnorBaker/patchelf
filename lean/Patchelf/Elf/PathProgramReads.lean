module

public import Patchelf.Elf.Ops.ReplacePath

public section
namespace Patchelf.Elf

/-- Bytes selected by a file-backed program record that overlaps the path pool.
    Carry the selected occurrence across a sequence of edits. -/
structure PathProgramRead where
  index : Nat
  header : ProgramHeader
  bytes : ByteArray
  mapped : Bool

/-- File-backed LOADs intersecting the payload's declared address window
    must agree with the offset observer throughout that window. -/
private def payloadMapping (e : ElfFile) (p : ProgramHeader) : Except String Bool := do
  let lo := p.vaddr.val
  let hi := lo + p.filesz.val
  let mut mapped := false
  for load in e.phdrs do
    if load.type == Layout.PhType.PT_LOAD && lo < load.vaddr.val + load.memsz.val &&
        load.vaddr.val < hi then
      if !(load.vaddr.val ≤ lo && hi ≤ load.vaddr.val + load.filesz.val &&
          p.offset.val + load.vaddr.val == load.offset.val + lo) then
        throw "ambiguous LOAD mapping of program payload overlapping .dynstr"
      mapped := true
  return mapped

def pathProgramReads (input : ByteArray) (e : ElfFile) : Except String (Array PathProgramRead) := do
  let some pool := e.dynstrIdx.bind (e.sections[·]?) | return #[]
  let mut reads := #[]
  for h : i in [:e.phdrs.size] do
    let p := e.phdrs[i]
    let lo := p.offset.val
    let hi := lo + p.filesz.val
    if hasProgramPayload p && lo < pool.offset.val + pool.encodedSize && pool.offset.val < hi then
      if hi > input.size then throw "program payload overlapping .dynstr is truncated"
      reads := reads.push ⟨i, p, input.extract lo hi, ← payloadMapping e p⟩
  return reads

/-- Reuse the original program bytes where a moved pool left them without a
    section. A current owner of the same byte must request the same value. -/
def restorePathProgramReads (reads : Array PathProgramRead) (out : ByteArray) : Except String ByteArray := do
  if reads.isEmpty then return out
  let dst := (← (parse out).mapError reprStr).elf
  let h := dst.header
  let mut owned := #[(0, h.ehsize.toNat), (h.phoff.val, h.phnum.toNat * Layout.phdrSize),
    (h.shoff.val, dst.sections.size * Layout.shdrSize)]
  for s in Decode.decodeShdrs out h.shoff.val h.shnum.toNat do
    if s.type != Layout.ShType.SHT_NOBITS && s.type != Layout.ShType.SHT_NULL then
      owned := owned.push (s.offset.val, s.size.val)
  for hp : i in [:dst.phdrs.size] do
    let p := dst.phdrs[i]
    if hasProgramPayload p && !reads.any (·.index == i) then
      owned := owned.push (p.offset.val, p.filesz.val)
  let mut result := out
  for read in reads do
    let p := read.header
    let some actual := dst.phdrs[read.index]? | throw "retained program record disappeared"
    if actual.write != p.write then throw "retained program record changed"
    if (← payloadMapping dst actual) != read.mapped then throw "retained program LOAD mapping changed"
    let start := p.offset.val
    let stop := start + p.filesz.val
    if stop > result.size then throw "retained program payload exceeds output"
    if result.extract start stop == read.bytes then continue
    for (off, size) in owned do
      let lo := max start off
      let hi := min stop (off + size)
      if lo < hi && read.bytes.extract (lo-start) (hi-start) != result.extract lo hi then
        throw "retained program payload conflicts with an emitted ELF field"
    result := read.bytes.copySlice 0 result start p.filesz.val
  return result

def retainPathProgramReads (input : ByteArray) (src : ElfFile) (out : ByteArray) : Except String ByteArray := do
  restorePathProgramReads (← pathProgramReads input src) out

end Patchelf.Elf
