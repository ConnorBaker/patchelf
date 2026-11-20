import Patchelf.Elf.ResolutionCache
namespace Patchelf.Elf.ResolutionCache
open Patchelf.Elf.Reader Patchelf.Elf.Writer Patchelf.Elf.Encoder
def originalRemoval (input : ByteArray) (e : ElfFile) :
    Except String (ByteArray × (Nat → Except String Nat)) := do
  let some (noteIdx, runtime) ← cacheOwner input e | return (input, pure)
  if noteIdx == 0 then return (input, pure)
  if e.header.shstrndx.toNat == noteIdx then
    throw "cannot remove resolution cache note: section name table index points to it"
  let some note := e.sections[noteIdx]? | throw "resolution cache section index out of bounds"
  let noteOff := note.offset.val
  let noteSize := note.encodedSize
  let phoff := e.header.phoff.val
  let shoff := e.header.shoff.val
  if noteOff + noteSize > input.size || phoff + e.phdrs.size * 56 > input.size ||
      shoff + e.sections.size * 64 > input.size then
    throw "resolution cache tables out of bounds"
  -- GROUP membership words and extended symbol indices are additional raw
  -- section-index consumers. Until their payload transport is implemented,
  -- reject only tables containing an ordinary reference affected by this drop.
  -- The leading GROUP word is flags, not a section index.
  for owner in e.sections do
    let kind := owner.type.raw
    if kind != 17 && kind != 18 then continue
    let off := owner.offset.val
    let size := owner.encodedSize
    if size % 4 != 0 || off + size > input.size then
      throw "cache removal requires whole bounded section-index words"
    let start := if kind == 17 then 1 else 0
    for i in [start:size / 4] do
      let index := (readU32 input (off + i * 4)).toNat
      if noteIdx ≤ index && index < e.sections.size then
        throw "cache removal requires GROUP or extended symbol section-index transport"
  let projected := runtime.any fun n => e.phdrs[n.segment]?.any fun p =>
    p.offset.val != n.area.pos || p.filesz.val != n.area.len
  let mut phdrs : Array ByteArray := #[]
  let mut indices : Array (Option Nat) := #[]
  for i in [:e.phdrs.size] do
    let row := input.extract (phoff + i * 56) (phoff + (i + 1) * 56)
    let kind := readU32 row 0
    let same := (kind == 1 || kind == 4) && (readU64 row 8).toNat == noteOff &&
      (readU64 row 32).toNat == noteSize
    if (if projected then runtime.any (·.segment == i) else same) then
      indices := indices.push none
      continue
    indices := indices.push (some phdrs.size)
    phdrs := phdrs.push row
  let mut output := splice input noteOff ⟨Array.replicate noteSize 0⟩
  output := splice output 56 (writeU16 phdrs.size.toUInt16)
  output := splice output 60 (writeU16 (e.sections.size - 1).toUInt16)
  if e.header.shstrndx.toNat > noteIdx then
    output := splice output 62 (writeU16 (e.header.shstrndx - 1))
  for i in [:phdrs.size] do
    let mut row := phdrs[i]!
    if readU32 row 0 == 6 then
      row := splice row 32 (writeU64 (phdrs.size * 56).toUInt64)
      row := splice row 40 (writeU64 (phdrs.size * 56).toUInt64)
      -- Upstream rewrites p_paddr to the elected PT_PHDR virtual address.
      row := splice row 24 (writeU64 (readU64 row 16))
    output := splice output (phoff + i * 56) row
  let adjust (index : UInt32) : UInt32 :=
    if index.toNat == noteIdx then 0
    else if index.toNat > noteIdx then index - 1 else index
  let mut destination := 0
  for i in [:e.sections.size] do
    if i == noteIdx then continue
    let mut row := input.extract (shoff + i * 64) (shoff + (i + 1) * 64)
    row := splice row 40 (writeU32 (adjust (readU32 row 40)))
    if readU32 row 4 == 4 || readU32 row 4 == 9 then
      row := splice row 44 (writeU32 (adjust (readU32 row 44)))
    output := splice output (shoff + destination * 64) row
    destination := destination + 1
  -- Both static and dynamic symbols contain section indices. Retain their
  -- section identity when removing a row before their owner; SHN_* sentinels
  -- and invalid source indices are not ordinary section references.
  for symtab in e.sections do
    if symtab.type != Layout.ShType.SHT_SYMTAB && symtab.type != Layout.ShType.SHT_DYNSYM then continue
    if symtab.encodedSize % 24 != 0 then throw "cache removal requires whole ELF64 symbol rows"
    for i in [:symtab.encodedSize / 24] do
      let pos := symtab.offset.val + i * 24
      let old := (readU16 output (pos + 6)).toNat
      if old == 0 || old >= 65280 || old >= e.sections.size then continue
      if old >= noteIdx then
        output := splice output (pos + 6) (writeU16 (if old == noteIdx then 0 else (old - 1).toUInt16))
        if old == noteIdx && readU8 output (pos + 4) &&& 15 == 3 then
          output := splice output (pos + 8) (writeU64 0)
  let target ← ClassView.view output
  let source ← ClassView.view input
  let before ← source.noteMeanings input
  let after ← target.noteMeanings output
  unless after.size == phdrs.size do throw "cache invalidation changes the program table extent"
  if after.any (fun rows => rows.any fun (kind,name,_) =>
      kind == ClassView.nixCacheNoteType.toNat && name == ClassView.nixCacheOwner) then
    throw "cache invalidation leaves a loader-visible note"
  for (notes,i) in before.toList.zipIdx do
    if runtime.any (·.segment == i) then continue
    let some transport := indices[i]? | throw "missing source program index"
    let retained ← match transport with
      | none => pure []
      | some j => do
        let some value := after[j]? | throw "missing retained program index"
        pure value
    unless retained == notes do
      throw "cache invalidation changes another mapped NOTE"
  return (output, fun i => do
    let some idx := indices[i]? | throw "retained program record index out of bounds"
    let some index := idx | throw "cache invalidation conflicts with a retained program payload"
    return index)


theorem sameRemoval : originalRemoval = fun b e => removeWithProgramMap b e := rfl
end Patchelf.Elf.ResolutionCache
#print axioms Patchelf.Elf.ResolutionCache.sameRemoval
