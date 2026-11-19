module

public import Std.Data.ByteSlice
public import Patchelf.Elf.Ops.ReplacePath

public section
namespace Patchelf.Elf

/-- The nominal LOAD interpretation of a program payload. Keep the contributing
    declarations on an ambiguous source so unrelated edits can leave them alone. -/
inductive PayloadMapping where
  | unmapped
  | mapped
  | ambiguous (support : Array (Nat × Nat × Nat × Nat))
  deriving BEq

private def payloadMapping (e : ElfFile) (p : ProgramHeader) : PayloadMapping := Id.run do
  let lo := p.vaddr.val
  let hi := lo + p.filesz.val
  let mut support := #[]
  let mut coherent := true
  for load in e.phdrs do
    if load.type == Layout.PhType.PT_LOAD && lo < load.vaddr.val + load.memsz.val &&
        load.vaddr.val < hi then
      support := support.push (load.offset.val, load.vaddr.val, load.filesz.val, load.memsz.val)
      coherent := coherent && load.vaddr.val ≤ lo && hi ≤ load.vaddr.val + load.filesz.val &&
        p.offset.val + load.vaddr.val == load.offset.val + lo
  return if support.isEmpty then .unmapped else if coherent then .mapped else .ambiguous support

/-- The source file extent, declared reader and its LOAD interpretation are
    elected together. Only the writer's actual ordinal map may change the index. -/
structure PathProgramRead where
  index : Nat
  header : ProgramHeader
  bytes : ByteSlice
  mapping : Thunk PayloadMapping
  role : ProgramReadRole

def pathProgramReads (input : ByteArray) (e : ElfFile) : Array PathProgramRead := Id.run do
  let some pool := e.dynstrIdx.bind (e.sections[·]?) | return #[]
  let mut reads := #[]
  for h : i in [:e.phdrs.size] do
    let p := e.phdrs[i]
    let lo := p.offset.val
    let hi := lo + p.filesz.val
    if hasProgramPayload p && lo < pool.offset.val + pool.encodedSize && pool.offset.val < hi then
      reads := reads.push ⟨i, p, input.toByteSlice lo hi, Thunk.mk fun _ => payloadMapping e p, programReadRole input e p⟩
  return reads

/-- Reuse the original program bytes where a moved pool left them without a
    section. A current owner of the same byte must request the same value. -/
def restorePathProgramReadsIn (reads : Array PathProgramRead) (dst : ElfFile) (out : ByteArray)
    (requireUsable : Bool := true) : Except String ByteArray := do
  if reads.isEmpty then return out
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
    match read.role with
    | .dynamic =>
      unless programReadRole out dst actual == .dynamic do throw "PT_DYNAMIC lost its linked runtime table or pool"
      continue
    | .interpreter path =>
      unless programReadRole out dst actual == .interpreter path do throw "PT_INTERP lost its interpreter path"
      continue
    | .opaque => pure ()
    if actual.write != p.write then throw "retained program record changed"
    let start := p.offset.val
    let stop := start + p.filesz.val
    let changed := out.toByteSlice start stop != read.bytes
    let mapping := read.mapping.get
    if requireUsable || changed then
      if read.bytes.size != p.filesz.val then throw "program payload overlapping .dynstr is truncated"
      if let .ambiguous _ := mapping then throw "ambiguous LOAD mapping of program payload overlapping .dynstr"
      if stop > result.size then throw "retained program payload exceeds output"
    if payloadMapping dst actual != mapping then throw "retained program LOAD mapping changed"
    if !changed then continue
    for (off, size) in owned do
      let lo := max start off
      let hi := min stop (off + size)
      if lo < hi && read.bytes.slice (lo-start) (hi-start) != result.toByteSlice lo hi then
        throw "retained program payload conflicts with an emitted ELF field"
    result := read.bytes.byteArray.copySlice read.bytes.start result start p.filesz.val
  return result

end Patchelf.Elf
