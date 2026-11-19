module

public import Patchelf.Elf.Ops.Rpath
public import Patchelf.Elf.Parser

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

/-- For a runtime table, every LOAD touching its virtual interval must map
    the entire section to its declared file bytes. -/
def hasSectionMapping (e : ElfFile) (s : Section) : Bool := Id.run do
  let mut found := false
  for p in e.phdrs do
    if p.type == Layout.PhType.PT_LOAD &&
        s.addr.val < p.vaddr.val + p.memsz.val && p.vaddr.val < s.addr.val + s.encodedSize then
      if !(p.vaddr.val ≤ s.addr.val && s.addr.val + s.encodedSize ≤ p.vaddr.val + p.filesz.val &&
          p.offset.val + s.addr.val == s.offset.val + p.vaddr.val) then return false
      found := true
  return found

/-- LOAD maps bytes and RELRO changes their permissions; stack permissions and
    NULL have no file payload. Other nonempty program records may read bytes
    independently of any section, including platform-specific segment types. -/
def hasProgramPayload (p : ProgramHeader) : Bool :=
  p.filesz.val > 0 &&
    ![Layout.PhType.PT_NULL, .PT_LOAD, .PT_GNU_STACK, .PT_GNU_RELRO].contains p.type

/-- Eligibility for editing one occupied string in the source pool. The fallback
    leaves the whole occurrence available to every string consumer. Unrecognized
    linked sections and version definitions currently require that fallback. -/
def exclusivePathAt? (input : ByteArray) (e : ElfFile) (v : ValidElfFile) (path : DynEntry) :
    Option (Nat × Nat) := do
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
  let disjoint := fun off size =>
    decide (IntervalDisjoint (pool.offset.val + start) (pool.offset.val + endOff) off (off + size))
  guard (disjoint 0 Layout.ehdrSize &&
    disjoint e.header.phoff.val (e.phdrs.size * Layout.phdrSize) &&
    disjoint e.header.shoff.val (e.sections.size * Layout.shdrSize))
  -- Nonempty file-backed program views can designate bytes that have no
  -- corresponding section. LOAD maps the bytes, RELRO limits writes to its
  -- memory range, and GNU_STACK sets stack permissions independently of them.
  guard (e.phdrs.all fun p => !hasProgramPayload p || disjoint p.offset.val p.filesz.val)
  let lo := occurrenceStart v.dynstr.bytes start
  let hits := fun (n : Nat) => lo ≤ n && n ≤ endOff
  let sh := Decode.decodeShdr input (e.header.shoff.val + di * Layout.shdrSize)
  guard (sh.offset == dyn.offset && sh.size.val % Layout.dynEntrySize == 0 &&
    sh.offset.val + sh.size.val ≤ input.size)
  -- The ordinary dynamic reader stops at DT_NULL. Upstream's sharing
  -- observation includes the remaining physical slots of the linked section.
  guard (e.phdrs.all (fun p => p.type != Layout.PhType.PT_DYNAMIC ||
    (p.vaddr == dyn.addr && p.filesz.val ≥ rows.size * Layout.dynEntrySize)))
  let mut pathCount := 0
  for i in [:sh.size.val / Layout.dynEntrySize] do
    let row := Decode.decodeDynEntry input (sh.offset.val + i * Layout.dynEntrySize)
    if (row.tag == .rpath || row.tag == .runpath) && row.value == path.value then
      pathCount := pathCount + 1
    else if row.tag == .needed || row.tag == .soname || row.tag == .rpath || row.tag == .runpath then
      guard (!hits row.value.toNat)
    else guard (knownPathConsumerFor e.header.machine.toNat row.tag)
  guard (pathCount == 1)
  for d in rows do
    match d.tag with
    | .strtab => guard (d.value.toNat == pool.addr.val)
    | .strsz => guard (d.value.toNat == pool.encodedSize)
    | .symtab | .verneed =>
      let idx ← if d.tag == .symtab then e.dynsymIdx else e.verneedIdx
      let s ← e.sections[idx]?
      guard (s.addr.val == d.value.toNat && s.link.toNat == pi && hasSectionMapping e s)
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
        guard (ty == Layout.ShType.SHT_GNU_VERNEED && e.verneedIdx == some i)
        let vn ← v.verneed
        -- Bound the adapter's chain decoder to the canonical, fully consumed
        -- representation. A malformed next pointer can escape its source table.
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
        guard (!vn.entries.any (fun n =>
          hits n.vn_file.toNat || n.aux.any (fun a => hits a.vna_name.toNat)))
      | _ => none
  return (start, endOff)

/-- Select the single path for the typed subcommand operation. -/
def exclusivePath? (input : ByteArray) (e : ElfFile) (v : ValidElfFile) :
    Option (Nat × Nat) := do
  let rows ← e.dynamic
  let #[path] := rows.filter (·.isRpathish) | none
  exclusivePathAt? input e v path

/-- Replace or scrub an exclusive source range. A longer replacement receives
a separately allocated string and leaves only the scrubbed old range here. -/
def rewritePathRange (pool : ByteArray) (start stop : Nat) (new : ByteArray) : ByteArray := Id.run do
  let mut bytes := pool
  for i in [start:stop] do bytes := bytes.set! i 88
  if new.size ≤ stop - start then
    bytes := new.copySlice 0 bytes start new.size
    bytes := bytes.set! (start + new.size) 0
  return bytes

/-- Replace a path in the same typed value that the ordinary encoder consumes.
    Only the selected source occurrence is overwritten. Empty paths, aliases,
    and unsupported ownership reuse an existing equal string or allocate a new one. -/
def replacePath (input : ByteArray) (template : ElfFile) (e : ValidElfFile)
    (forceRpath : Bool) (path : String) (h : e.dynamic.isSome) : ValidElfFile := Id.run do
  let fallback := fun () =>
    match e.dynstr.findOffsetOf path.toUTF8 with
    | some off => { e with dynamic := e.dynamic.map (fun d => d.setRpathTag forceRpath off) }
    | none => modifyRPath e forceRpath .set path h
  let some (start, stop) := exclusivePath? input template e | return fallback ()
  let new := path.toUTF8
  let fits := new.size ≤ stop - start
  let bytes := rewritePathRange e.dynstr.bytes start stop new
  if wf : (⟨bytes⟩ : StringTable).WellFormed then
    let pool : StringSection := ⟨bytes, wf⟩
    if bound : e.dynstr.size ≤ pool.size then
      if atPath : start < pool.size then
        let v : ValidElfFile := { e with
          dynstr := pool
          dynsym := e.dynsym.map (fun d => SymbolSection.rebase bound d)
          dynamic := e.dynamic.map (fun d => DynamicSection.rebase bound d) }
        if fits then return { v with dynamic := v.dynamic.map (fun d => d.setRpathTag forceRpath ⟨start, atPath⟩) }
        return growDynstrDynamicOp v path (fun _ off d => d.setRpathTag forceRpath off)
  return fallback ()

end Patchelf.Elf
