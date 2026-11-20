module

public import Std.Data.ByteSlice
public import Patchelf.Elf.Ops.ReplacePath

public section
namespace Patchelf.Elf

/-- The source file extent, declared reader and its LOAD interpretation are
    elected together. Only the writer's actual ordinal map may change the index. -/
structure PathProgramRead where
  index : Nat
  header : ProgramHeader
  bytes : ByteSlice
  mapping : Thunk PayloadMapping
  role : ProgramReadRole

def programReadsIn (input : ByteArray) (e : ElfFile) (sectionIndex : Option Nat)
    (width : Section → Nat := Section.encodedSize) : Array PathProgramRead := Id.run do
  let some owner := sectionIndex.bind (e.sections[·]?) | return #[]
  let mut reads := #[]
  for h : i in [:e.phdrs.size] do
    let p := e.phdrs[i]
    let lo := p.offset.val
    let hi := lo + p.filesz.val
    if hasProgramPayload p && lo < owner.offset.val + width owner && owner.offset.val < hi then
      reads := reads.push ⟨i, p, input.toByteSlice lo hi, Thunk.mk fun _ => payloadMapping e p, programReadRole input e p⟩
  return reads

def pathProgramReads (input : ByteArray) (e : ElfFile) : Array PathProgramRead :=
  programReadsIn input e e.dynstrIdx

/-- Ancillary program clients of the original and proposed fitting interpreter storage. The set
    request deliberately changes PT_INTERP itself. -/
def interpreterProgramReads (input : ByteArray) (e : ElfFile) (path : ByteArray) : Array PathProgramRead :=
  (programReadsIn input e e.interpIdx (fun s => max s.encodedSize (path.size + 1))).filter
    (fun read => read.header.type != Layout.PhType.PT_INTERP)

/-- A proposed fitting assignment and an elected opaque extent can share
    bytes exactly when their assignments agree throughout the intersection. -/
def PathProgramRead.conflicts (read : PathProgramRead) (at_ : Nat) (bytes : ByteArray) : Bool :=
  let lo := max at_ read.header.offset.val
  let hi := min (at_ + bytes.size) (read.header.offset.val + read.header.filesz.val)
  read.role == .opaque && lo < hi &&
    bytes.toByteSlice (lo-at_) (hi-at_) != read.bytes.slice (lo-read.header.offset.val) (hi-read.header.offset.val)

/-- Prefer a fitting placement unless its byte assignments disagree with a
    selected source client. The optional mask requests the existing ELF mover. -/
def interpreterMove (input : ByteArray) (e : ElfFile) (path : ByteArray) : Option (Array Bool) :=
  e.interpIdx.bind fun i => do
    let s ← e.sections[i]?
    if (interpreterProgramReads input e path).any (·.conflicts s.offset.val (path.push 0))
    then some (Array.ofFn (n := e.sections.size) (fun j => j.val == i)) else none

/-- Reuse the original program bytes where a moved pool left them without a
    section. A current owner of the same byte must request the same value. -/
def restorePathProgramReadsIn (reads : Array PathProgramRead) (dst : ElfFile) (out : ByteArray)
    (requireUsable : Bool := true) (storage : String := ".dynstr") : Except String ByteArray := do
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
      if read.bytes.size != p.filesz.val then throw s!"program payload overlapping {storage} is truncated"
      if let .ambiguous _ := mapping then throw s!"ambiguous LOAD mapping of program payload overlapping {storage}"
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
