module

import all Std.Data.ByteSlice

public import Patchelf.Elf.Parser
public import Patchelf.Elf.ClassCacheNotes

@[expose] public section

namespace Patchelf.Elf.FileTrailer

/-- Whole-file equality uses Lean's native read-only slice comparison in compiled clients. -/
@[implicit_reducible] def imageBEq : BEq ByteArray :=
  ⟨fun a b => (ByteSlice.ofByteArray a).beq (ByteSlice.ofByteArray b)⟩

@[csimp] theorem byteArray_instBEq_eq : ByteArray.instBEq = imageBEq := by
  apply congrArg BEq.mk
  funext a b
  change (a == b) = _
  simp [ByteSlice.beq, ByteSlice.toByteArray, ByteSlice.ofByteArray,
    ByteSlice.size, ByteSlice.start, ByteSlice.stop, ByteSlice.byteArray]

/-- A nonempty half-open range of actual file bytes. -/
structure Interval where
  start : Nat
  stop : Nat

def addRange (rs : Array Interval) (start size : Nat) : Array Interval :=
  if size == 0 then rs else rs.push ⟨start, start + size⟩

structure Ownership where
  ranges : Array Interval
  recordsEnd : Nat
  stop : Nat

/-- Consult the wire declarations, including padding in typed sections.
    Empty, null and memory-only ranges do not own file bytes. -/
def ownership (bytes : ByteArray) (elf : ElfFile) : Ownership := Id.run do
  let h := elf.header
  let mut rs := addRange #[] 0 h.ehsize.toNat
  rs := addRange rs h.phoff.val (h.phnum.toNat * h.phentsize.toNat)
  rs := addRange rs h.shoff.val (h.shnum.toNat * h.shentsize.toNat)
  for sh in Decode.decodeShdrs bytes h.shoff.val h.shnum.toNat do
    if sh.type != Layout.ShType.SHT_NULL && sh.type != Layout.ShType.SHT_NOBITS then
      rs := addRange rs sh.offset.val sh.size.val
  let recordsEnd := rs.foldl (fun x r => max x r.stop) 0
  for ph in elf.phdrs do
    if ph.type != Layout.PhType.PT_NULL then rs := addRange rs ph.offset.val ph.filesz.val
  return ⟨rs, recordsEnd, rs.foldl (fun x r => max x r.stop) recordsEnd⟩

/-- After another editor appends ELF records, an application's old trailer can
    lie in a hole between live ranges. Record holes separately from the suffix. -/
structure Input where
  body : ByteArray
  holes : Array Interval

def split (source : ByteArray) (elf : ElfFile) : Input := Id.run do
  let own := ownership source elf
  let mut last := 0
  let mut holes := #[]
  for r in own.ranges.qsort (fun a b => a.start < b.start) do
    if last < min r.start source.size then holes := holes.push ⟨last, min r.start source.size⟩
    last := max last r.stop
  if own.stop ≥ source.size then return ⟨source,holes⟩
  -- A later LOAD can map a page beyond its nominal file extent. Keep observed
  -- bytes available to readers and use the existing hole-restoration policy.
  let stop := max own.stop ((ClassView.noteReadEnd source).toOption.getD 0)
  if own.stop < stop then holes := holes.push ⟨own.stop,stop⟩
  return ⟨source.extract 0 stop,holes⟩

def hasData (bytes : ByteArray) (r : Interval) : Bool := Id.run do
  for i in [r.start:r.stop] do
    if bytes[i]! != 0 then return true
  return false

/-- Preserve a mapped tail which the section encoder left unwritten only when
    these same file bytes backed the same virtual addresses in the source. -/
def backedTail (old new : ElfFile) (start stop : Nat) : Bool :=
  new.phdrs.any fun p =>
    p.type == Layout.PhType.PT_LOAD && p.offset.val ≤ start && stop ≤ p.offset.val + p.filesz.val &&
    old.phdrs.any fun q => q.type == p.type && q.offset == p.offset && q.vaddr == p.vaddr &&
      stop ≤ q.offset.val + q.filesz.val

/-- Nonzero unowned intervals can contain application data. Keep an intact
    interval at its original position when the new layout leaves it free, or
    put the whole interval after the ELF when its old position is occupied.
    Keep a separate copy for a newly owned position, even if that owner's
    bytes happen to agree today. Leave a true input trailer last so an
    EOF-relative reader can still find it. This is a conservative retention
    policy. ELF does not identify arbitrary application payloads in holes. -/
def restore (source : ByteArray) (old : ElfFile) (input : Input) (newBody : ByteArray) :
    Except String ByteArray := do
  if newBody == input.body then return source
  let holes := input.holes.filter (hasData source)
  if holes.isEmpty && input.body.size == source.size then return newBody
  let after ← (parse newBody).mapError fun e => s!"parse failed: {repr e}"
  let own := ownership newBody after.elf
  let mut out := newBody
  if own.stop > out.size then
    unless own.recordsEnd ≤ out.size && own.stop ≤ input.body.size &&
        backedTail old after.elf out.size own.stop do
      throw "emitted ELF extends past its file-backed data"
    out := source.copySlice out.size out out.size (own.stop - out.size)
  let mut displaced := #[]
  for r in holes do
    let len := r.stop - r.start
    let free := !own.ranges.any (fun span => r.start < span.stop && span.start < r.stop)
    if free && r.stop ≤ out.size && source.extract r.start r.stop == out.extract r.start r.stop then continue
    if free && r.stop ≤ out.size && !hasData out r then
      out := source.copySlice r.start out r.start len
    else
      displaced := displaced.push r
  for r in displaced do
    out := source.copySlice r.start out out.size (r.stop - r.start)
  return source.copySlice input.body.size out out.size (source.size - input.body.size)

end Patchelf.Elf.FileTrailer
