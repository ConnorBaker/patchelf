import ErasePhases
namespace Patchelf.Elf.ResolutionCache.Phases
open Encoder Reader Writer

def programRows (put : α → Nat → ByteArray → α) (phoff : Nat) (phdrs : Array ByteArray) (start : α) : Except String α := do
  let mut output := start
  for i in [:phdrs.size] do
    let mut row := phdrs[i]!
    if readU32 row 0 == 6 then
      row := splice row 32 (writeU64 (phdrs.size * 56).toUInt64)
      row := splice row 40 (writeU64 (phdrs.size * 56).toUInt64)
      -- Upstream rewrites p_paddr to the elected PT_PHDR virtual address.
      row := splice row 24 (writeU64 (readU64 row 16))
    output := put output (phoff + i * 56) row
  return output

def sectionRows (put : α → Nat → ByteArray → α) (e : ElfFile) (input : ByteArray) (noteIdx shoff : Nat) (start : α) : Except String (α × Bool) := do
  let mut output := start
  let mut allowed := true
  for i in [:e.sections.size] do
    if i == noteIdx then continue
    let row := input.extract (shoff+i*64) (shoff+(i+1)*64)
    let start := shoff + (if i < noteIdx then i else i-1) * 64
    let (ok,bytes) ← compactRow e input row noteIdx start
    allowed := allowed && ok
    output := put output start bytes
  return (output,allowed)

def symbolRows (put : α → Nat → ByteArray → α) (byte : α → Nat → UInt8) (word16 : α → Nat → UInt16)
    (e : ElfFile) (noteIdx : Nat) (start : α) : Except String α := do
  let mut output := start
  for symtab in e.sections do
    if symtab.type != Layout.ShType.SHT_SYMTAB && symtab.type != Layout.ShType.SHT_DYNSYM then continue
    if symtab.encodedSize % 24 != 0 then throw "cache removal requires whole ELF64 symbol rows"
    for i in [:symtab.encodedSize / 24] do
      let pos := symtab.offset.val + i * 24
      let old := (word16 output (pos + 6)).toNat
      if old == 0 || old >= 65280 || old >= e.sections.size then continue
      if old >= noteIdx then
        output := put output (pos + 6) (writeU16 (if old == noteIdx then 0 else (old - 1).toUInt16))
        if old == noteIdx && byte output (pos + 4) &&& 15 == 3 then
          output := put output (pos + 8) (writeU64 0)
  return output

def layout (put : α → Nat → ByteArray → α) (byte : α → Nat → UInt8) (word16 : α → Nat → UInt16)
    (input : ByteArray) (e : ElfFile) (noteIdx noteOff noteSize phoff shoff : Nat) (phdrs : Array ByteArray) (init : α)
    (k : α → Except String δ) : Except String δ := do
  let mut output := put init noteOff ⟨Array.replicate noteSize 0⟩
  output := put output 56 (writeU16 phdrs.size.toUInt16)
  output := put output 60 (writeU16 (e.sections.size - 1).toUInt16)
  if e.header.shstrndx.toNat > noteIdx then
    output := put output 62 (writeU16 (e.header.shstrndx - 1))
  let out ← programRows put phoff phdrs output
  let (out,allowed) ← sectionRows put e input noteIdx shoff out
  let out ← symbolRows put byte word16 e noteIdx out
  unless allowed do throw "cache sh_info transport conflicts with an independently declared payload"
  k out

def runLayout (put : α → Nat → ByteArray → α) (byte : α → Nat → UInt8) (word16 : α → Nat → UInt16)
    (input : ByteArray) (e : ElfFile) (noteIdx noteOff noteSize phoff shoff : Nat) (phdrs : Array ByteArray) (init : α)
    (k : α → Except String δ) : Except String δ := do
  let mut output := put init noteOff ⟨Array.replicate noteSize 0⟩
  output := put output 56 (writeU16 phdrs.size.toUInt16)
  output := put output 60 (writeU16 (e.sections.size - 1).toUInt16)
  if e.header.shstrndx.toNat > noteIdx then
    output := put output 62 (writeU16 (e.header.shstrndx - 1))
  for i in [:phdrs.size] do
    let mut row := phdrs[i]!
    if readU32 row 0 == 6 then
      row := splice row 32 (writeU64 (phdrs.size * 56).toUInt64)
      row := splice row 40 (writeU64 (phdrs.size * 56).toUInt64)
      -- Upstream rewrites p_paddr to the elected PT_PHDR virtual address.
      row := splice row 24 (writeU64 (readU64 row 16))
    output := put output (phoff + i * 56) row
  let mut allowed := true
  for i in [:e.sections.size] do
    if i == noteIdx then continue
    let row := input.extract (shoff+i*64) (shoff+(i+1)*64)
    let start := shoff + (if i < noteIdx then i else i-1) * 64
    let (ok,bytes) ← compactRow e input row noteIdx start
    allowed := allowed && ok
    output := put output start bytes
  -- Both static and dynamic symbols contain section indices. Retain their
  -- section identity when removing a row before their owner; SHN_* sentinels
  -- and invalid source indices are not ordinary section references.
  for symtab in e.sections do
    if symtab.type != Layout.ShType.SHT_SYMTAB && symtab.type != Layout.ShType.SHT_DYNSYM then continue
    if symtab.encodedSize % 24 != 0 then throw "cache removal requires whole ELF64 symbol rows"
    for i in [:symtab.encodedSize / 24] do
      let pos := symtab.offset.val + i * 24
      let old := (word16 output (pos + 6)).toNat
      if old == 0 || old >= 65280 || old >= e.sections.size then continue
      if old >= noteIdx then
        output := put output (pos + 6) (writeU16 (if old == noteIdx then 0 else (old - 1).toUInt16))
        if old == noteIdx && byte output (pos + 4) &&& 15 == 3 then
          output := put output (pos + 8) (writeU64 0)
  unless allowed do throw "cache sh_info transport conflicts with an independently declared payload"
  k output

def select (input : ByteArray) (e : ElfFile) (noteIdx : Nat) (runtime : Option ClassView.RuntimeCacheNote)
    (k : Nat → Nat → Nat → Nat → Array ByteArray → Array (Option Nat) → Except String δ) : Except String δ := do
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
  k noteOff noteSize phoff shoff phdrs indices

theorem selected (input : ByteArray) (e : ElfFile) (noteIdx : Nat) (rt : Option ClassView.RuntimeCacheNote) (k) :
    build input e noteIdx rt k = select input e noteIdx rt (fun off len ph sh phdrs idx =>
      runLayout splice readU8 readU16 input e noteIdx off len ph sh phdrs input (fun out => k out phdrs idx)) := by rfl

theorem layout_eq (p : α → Nat → ByteArray → α) (b : α → Nat → UInt8) (w : α → Nat → UInt16)
    (s : ByteArray) (e : ElfFile) (n off len ph sh : Nat) (phs : Array ByteArray) (a : α)
    (k : α → Except String δ) :
    runLayout p b w s e n off len ph sh phs a k = layout p b w s e n off len ph sh phs a k := by
  simp only [runLayout,layout,programRows,sectionRows,symbolRows,pure_bind,bind_assoc,bind_pure]

end Patchelf.Elf.ResolutionCache.Phases
