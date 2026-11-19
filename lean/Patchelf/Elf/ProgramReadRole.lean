module

public import Std.Data.ByteSlice
public import Patchelf.Elf.Parser

public section
namespace Patchelf.Elf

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

/-- The nominal LOAD interpretation of a program payload. Keep the contributing
    declarations on an ambiguous source so unrelated edits can leave them alone. -/
inductive PayloadMapping where
  | unmapped
  | mapped
  | ambiguous (support : Array (Nat × Nat × Nat × Nat))
  deriving BEq

def payloadMapping (e : ElfFile) (p : ProgramHeader) : PayloadMapping := Id.run do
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

/-- A uniquely bound PT_DYNAMIC reads entries through DT_NULL. Its declared
    tail can extend over other live data. Require agreement with the actual
    section, linked pool and nominal LOAD mappings before using that meaning. -/
private def boundDynamic (input : ByteArray) (e : ElfFile) (p : ProgramHeader) : Bool := Id.run do
  let some dyn := e.dynamicIdx.bind (e.sections[·]?) | return false
  let some poolIndex := e.dynstrIdx | return false
  let some pool := e.sections[poolIndex]? | return false
  let some rows := e.dynamic | return false
  if e.phdrs.countP (fun (ph : ProgramHeader) => ph.type == Layout.PhType.PT_DYNAMIC) != 1 ||
      p.type != Layout.PhType.PT_DYNAMIC || p.offset != dyn.offset || p.vaddr != dyn.addr ||
      dyn.link.toNat != poolIndex || !hasSectionMapping e dyn || !hasSectionMapping e pool ||
      p.offset.val + p.filesz.val > input.size || p.filesz.val < rows.size * Layout.dynEntrySize ||
      p.memsz.val < rows.size * Layout.dynEntrySize || !(rows.back?.any (·.tag == .null)) then return false
  let pointers := rows.filter (·.tag == .strtab)
  let lengths := rows.filter (·.tag == .strsz)
  return pointers.size == 1 && lengths.size == 1 &&
    pointers[0]?.any (·.value.toNat == pool.addr.val) && lengths[0]?.any (·.value.toNat == pool.encodedSize) &&
    (Decode.decodeDynamic input p.offset.val (p.filesz.val / Layout.dynEntrySize)).isEqv rows (fun a b => a.tag == b.tag && a.value == b.value)

/-- Actual file selection and both NUL observations. Linux load_elf_binary
    (fs/binfmt_elf.c in v6.12) checks the last byte of the declared extent
    before passing its first C string to open_exec. Platform pathname limits
    and filesystem resolution are separate conditions. -/
def programInterpreterDesignates (input : ByteArray) (p : ProgramHeader) (path : ByteArray) : Bool :=
  let start := p.offset.val
  let stop := start + p.filesz.val
  p.type == Layout.PhType.PT_INTERP && path.size < p.filesz.val && stop ≤ input.size &&
    input.toByteSlice start (start + path.size) == path.toByteSlice &&
    input[start + path.size]? == some 0 && input[stop-1]? == some 0

private def boundInterpreter? (input : ByteArray) (e : ElfFile) (p : ProgramHeader) : Option ByteArray := do
  let interp ← e.interpIdx.bind (e.sections[·]?)
  let path ← e.interp.bind fun bytes => StringTable.findNullFrom bytes 0 0
  guard (e.phdrs.countP (fun (ph : ProgramHeader) => ph.type == Layout.PhType.PT_INTERP) == 1 &&
    p.offset == interp.offset && p.vaddr == interp.addr && programInterpreterDesignates input p path)
  return path

inductive ProgramReadRole where
  | opaque
  | dynamic
  | interpreter (path : ByteArray)
  deriving BEq

/-- A program reader uses its structured interpretation only after binding it
    to the actual section and runtime read. Other payloads retain their bytes. -/
def programReadRole (input : ByteArray) (e : ElfFile) (p : ProgramHeader) : ProgramReadRole :=
  if p.type == Layout.PhType.PT_DYNAMIC && boundDynamic input e p then .dynamic
  else if p.type == Layout.PhType.PT_INTERP then
    ((boundInterpreter? input e p).map ProgramReadRole.interpreter).getD .opaque
  else .opaque

end Patchelf.Elf
