module

public import Patchelf.Elf.Ops.Rpath
public import Patchelf.Elf.PathBytes
public import Patchelf.Elf.ProgramReadRole
public import Patchelf.Elf.VersionDefinitions
public import Patchelf.Elf.MappedPathSet

@[expose] public section
namespace Patchelf.Elf

/-- Find the occupied string containing the selected path. A reference before
    its start may name a longer string whose suffix is the path. -/
def occurrenceStart (pool : ByteArray) (off : Nat) : Nat := Id.run do
  let mut start := 0
  for i in [:off] do
    if pool[i]? == some 0 then start := i + 1
  return start

/-- Restrict scrubbing to ordinary gABI tags and the GNU count tags whose
    values introduce no additional dynamic-string consumer. Unknown extensions
    can designate tables with name offsets of their own. -/
def knownPathConsumer (tag : DynTag) : Bool :=
  match tag with
  | .raw n _ => (2 ≤ n && n ≤ 30) || (32 ≤ n && n ≤ 37) ||
      n == 0x6ffffff9 || n == 0x6ffffffa || n == 0x6fffffff
  | _ => true

/-- The PowerPC64 processor supplement defines DT_PPC64_OPT as a flag word.
    The same numeric tag on another machine has its own psABI meaning. -/
def knownPathConsumerFor (machine : Nat) (tag : DynTag) : Bool :=
  knownPathConsumer tag || (machine == 21 && tag.encodeU64 == 0x70000003)

/-- Eligibility for editing one occupied string in the source pool. The fallback
    leaves the whole occurrence available to every string consumer. A newly eligible GNU
    definition table must be corroborated with its runtime owner. -/
def exclusiveSlotFrom? (input : ByteArray) (e : ElfFile) (v : ValidElfFile) (path : DynEntry)
    (definitions : Option (ClassView.SourceDefinitions input) := none) (request : Option ByteArray := none) :
    Option ((Nat × Nat) × Option { slot : ClassView.MappedPathSet.VersionSlot input //
      ∃ area index old, ClassView.MappedPathSet.SlotFrom area index old (request.getD .empty) slot }) := do
  let pi ← e.dynstrIdx
  let di ← e.dynamicIdx
  let pool ← e.sections[pi]?
  let dyn ← e.sections[di]?
  let rows ← e.dynamic
  guard path.isRpathish
  let start := path.value.toNat
  let old ← v.dynstr.toTable.lookup start
  guard (start > 0 && old.size > 0 && pi != e.header.shstrndx.toNat)
  guard (dyn.link.toNat == pi && e.ptDynamicAgreement && hasSectionMapping e pool)
  let sourcePool := Decode.decodeShdr input (e.header.shoff.val + pi * Layout.shdrSize)
  let poolEnd := sourcePool.offset.val + sourcePool.size.val
  guard (sourcePool.type == Layout.ShType.SHT_STRTAB && sourcePool.offset == pool.offset &&
    sourcePool.size.val == pool.encodedSize && poolEnd ≤ input.size &&
    input.extract sourcePool.offset.val poolEnd == v.dynstr.bytes &&
    e.dynstr.map (·.bytes) == some v.dynstr.bytes)
  let endOff := start + old.size
  let mut certified := none
  let mut writableEnd := endOff
  let disjoint := fun off size =>
    decide (IntervalDisjoint (pool.offset.val + start) (pool.offset.val + endOff) off (off + size))
  guard (disjoint 0 Layout.ehdrSize &&
    disjoint e.header.phoff.val (e.phdrs.size * Layout.phdrSize) &&
    disjoint e.header.shoff.val (e.sections.size * Layout.shdrSize))
  -- Nonempty file-backed program views can designate bytes that have no
  -- corresponding section. LOAD maps the bytes, RELRO limits writes to its
  -- memory range, and GNU_STACK sets stack permissions independently of them.
  guard <| e.phdrs.all fun p => !hasProgramPayload p || disjoint p.offset.val p.filesz.val ||
    match programReadRole input e p with
    | .dynamic => disjoint p.offset.val (rows.size * Layout.dynEntrySize)
    | .interpreter name =>
      disjoint p.offset.val (name.size + 1) && disjoint (p.offset.val + p.filesz.val - 1) 1
    | .opaque => false
  let lo := occurrenceStart v.dynstr.bytes start
  let hits := fun (n : Nat) => lo ≤ n && n ≤ endOff
  let sh := Decode.decodeShdr input (e.header.shoff.val + di * Layout.shdrSize)
  guard (sh.offset == dyn.offset && sh.size.val % Layout.dynEntrySize == 0 &&
    sh.offset.val + sh.size.val ≤ input.size)
  -- The ordinary dynamic reader stops at DT_NULL. Upstream's sharing
  -- observation includes the remaining physical slots of the linked section.
  guard (e.phdrs.all (fun p => p.type != Layout.PhType.PT_DYNAMIC ||
    (p.vaddr == dyn.addr && p.filesz.val ≥ rows.size * Layout.dynEntrySize)))
  guard (!definitions.any fun observed => observed.val.names.any fun (off,_) => hits off)
  let mut pathCount := 0
  for i in [:sh.size.val / Layout.dynEntrySize] do
    let row := Decode.decodeDynEntry input (sh.offset.val + i * Layout.dynEntrySize)
    if (row.tag == .rpath || row.tag == .runpath) && row.value == path.value then
      pathCount := pathCount + 1
    else if row.tag == .needed || row.tag == .soname || row.tag == .rpath || row.tag == .runpath then
      guard (!hits row.value.toNat)
    else if ClassView.verdefTag row.tag.encodeU64.toNat then
      guard (definitions.isSome && i < rows.size)
    else guard (knownPathConsumerFor e.header.machine.toNat row.tag)
  guard (pathCount == 1)
  let mut splitVersionRoot := false
  for d in rows do
    match d.tag with
    | .strtab => guard (d.value.toNat == pool.addr.val)
    | .strsz => guard (d.value.toNat == pool.encodedSize)
    | .symtab | .verneed =>
      let idx ← if d.tag == .symtab then e.dynsymIdx else e.verneedIdx
      let s ← e.sections[idx]?
      guard (s.link.toNat == pi && hasSectionMapping e s)
      if s.addr.val != d.value.toNat then
        guard (d.tag == .verneed)
        splitVersionRoot := true
    | _ => pure ()
  for i in [:e.sections.size] do
    let s ← e.sections[i]?
    let physical := Decode.decodeShdr input (e.header.shoff.val + i * Layout.shdrSize)
    if i != pi && physical.type != Layout.ShType.SHT_NOBITS && physical.size.val != 0 then
      guard (disjoint physical.offset.val physical.size.val)
    if s.link.toNat == pi && i != di then
      match s.content with
      | .dynsym symbols => guard (!symbols.any (fun sym => hits sym.st_name.toNat))
      | .raw ty _ _ =>
        if ty == Layout.ShType.SHT_GNU_VERDEF && definitions.any (·.val.index == i) then continue
        guard (ty == Layout.ShType.SHT_GNU_VERNEED && e.verneedIdx == some i)
        let vn ← v.verneed
        -- Bound the adapter's chain decoder to the canonical, fully consumed
        -- representation. A malformed next pointer can escape its source table.
        let canonical : Option Unit := do
          guard (s.info.toNat == vn.entries.size)
          let mut size := 0
          for j in [:vn.entries.size] do
            let n ← vn.entries[j]?
            let count := n.aux.size
            let length := 16 + count * 16
            guard (n.vn_cnt.toNat == count && n.vn_aux.toNat == 16 &&
              n.vn_next.toNat == (if j + 1 == vn.entries.size then 0 else length))
            for k in [:count] do
              let a ← n.aux[k]?
              guard (a.vna_next.toNat == (if k + 1 == count then 0 else 16))
            size := size + length
          guard (size == s.encodedSize)
        if canonical.isNone then
          guard request.isSome
          let slot ← (ClassView.MappedPathSet.versionSlotFrom input ⟨pool.offset.val,pool.encodedSize⟩ start old (request.getD .empty)).toOption
          certified := some ⟨slot.val, _, _, _, slot.property⟩
          writableEnd := start + slot.val.stop
          splitVersionRoot := false
        else
          guard (!vn.entries.any (fun n =>
            hits n.vn_file.toNat || n.aux.any (fun a => hits a.vna_name.toNat)))
      | _ => none
  guard (!splitVersionRoot)
  return ((start, writableEnd),certified)

def exclusiveSlotAt? (input : ByteArray) (e : ElfFile) (v : ValidElfFile) (path : DynEntry)
    (definitions : Option (ClassView.SourceDefinitions input) := none) (request : Option ByteArray := none) :=
  (exclusiveSlotFrom? input e v path definitions request).map fun (bounds,slot) => (bounds,slot.map Subtype.val)

def exclusivePathAt? (input : ByteArray) (e : ElfFile) (v : ValidElfFile) (path : DynEntry)
    (definitions : Option (ClassView.SourceDefinitions input) := none) (request : Option ByteArray := none) :=
  Prod.fst <$> exclusiveSlotAt? input e v path definitions request

/-- Select the single path for the typed subcommand operation. -/
def exclusivePath? (input : ByteArray) (e : ElfFile) (v : ValidElfFile) (definitions : Option (ClassView.SourceDefinitions input) := none) (request : Option ByteArray := none) :
    Option (Nat × Nat) := do
  let rows ← e.dynamic
  let #[path] := rows.filter (·.isRpathish) | none
  exclusivePathAt? input e v path definitions request

/-- Append an ELF string without imposing a text encoding on its bytes. -/
def StringTable.appendPathBytes (pool : StringTable) (path : ByteArray) : StringSection :=
  let body := pool.bytes ++ path
  ⟨body.push 0, Or.inr ⟨by simp [ByteArray.size_push], by
    change (body.data.push 0)[(body.data.push 0).size - 1] = 0
    simpa only [Array.size_push, Nat.add_sub_cancel] using (Array.getElem_push_eq (xs := body.data) (x := 0))⟩⟩

def setPathInPool (e : ValidElfFile) (forceRpath : Bool) (pool : StringSection)
    (grow : e.dynstr.size ≤ pool.size) (off : Fin pool.size) : ValidElfFile :=
  { e with
    dynstr := pool
    dynsym := e.dynsym.map (·.rebase grow)
    dynamic := e.dynamic.map (fun d => (d.rebase grow).setRpathTag forceRpath off) }

/-- Use the selected range for a fitting replacement, or append the original
    path bytes to the pool. Existing offsets are rebased by the size proof. -/
def replacePathAt (e : ValidElfFile) (forceRpath : Bool) (path : ByteArray)
    (range : Option (Nat × Nat)) : ValidElfFile := Id.run do
  let append := fun (base : StringSection) (bound : e.dynstr.size ≤ base.size) =>
    let pool := base.toTable.appendPathBytes path
    have length : pool.size = base.size + path.size + 1 := by
      simp [pool, StringTable.appendPathBytes, ByteArray.size_push]
    setPathInPool e forceRpath pool (by omega) ⟨base.size, by omega⟩
  if empty : e.dynstr.size = 0 then
    let initial : StringSection := ⟨⟨#[0]⟩, Or.inr ⟨by decide, rfl⟩⟩
    return append initial (by rw [empty]; exact Nat.zero_le _)
  let fallback := fun () =>
    match e.dynstr.findOffsetOf path with
    | some off => { e with dynamic := e.dynamic.map (fun d => d.setRpathTag forceRpath off) }
    | none => append e.dynstr (Nat.le_refl _)
  let some (start, stop) := range | return fallback ()
  let bytes := rewritePathRange e.dynstr.bytes start stop path
  if wf : (⟨bytes⟩ : StringTable).WellFormed then
    let pool : StringSection := ⟨bytes, wf⟩
    if bound : e.dynstr.size ≤ pool.size then
      if atPath : start < pool.size then
        if path.size ≤ stop - start then return setPathInPool e forceRpath pool bound ⟨start, atPath⟩
        return append pool bound
  return fallback ()

def replacePathBytes (input : ByteArray) (template : ElfFile) (e : ValidElfFile)
    (forceRpath : Bool) (path : ByteArray) (_h : e.dynamic.isSome)
    (definitions : Option (ClassView.SourceDefinitions input) := none) :=
  replacePathAt e forceRpath path (exclusivePath? input template e definitions (some path))

def replacePath (input : ByteArray) (template : ElfFile) (e : ValidElfFile)
    (forceRpath : Bool) (path : String) (h : e.dynamic.isSome)
    (definitions : Option (ClassView.SourceDefinitions input) := none) : ValidElfFile :=
  replacePathBytes input template e forceRpath path.toUTF8 h definitions

end Patchelf.Elf
