module

public import Patchelf.Elf.ClassView
public import Patchelf.Elf.ProgramTablePlacement

public section
namespace Patchelf.Elf.ClassView

open Layout

private def readPrograms (v : View) (bs : ByteArray) : Array ProgramHeader :=
  v.segments.mapIdx fun i _ =>
    let f := v.format
    let get := f.field bs f.program (v.pht.pos + i * f.program.size)
    ⟨⟨(get .kind).toUInt32⟩, (get .flags).toUInt32, ⟨get .offset⟩, ⟨get .address⟩,
      ⟨get .physicalAddress⟩, ⟨get .fileSize⟩, ⟨get .memorySize⟩, ⟨get .alignment⟩⟩

private def putProgram (f : Format) (out : ByteArray) (pos : Nat) (p : ProgramHeader) :
    Except String ByteArray :=
  let fields : List (Slot × Nat) :=
    [(.kind, p.type.raw.toNat), (.flags,p.flags.toNat), (.offset,p.offset.val), (.address,p.vaddr.val),
     (.physicalAddress,p.paddr.val), (.fileSize,p.filesz.val), (.memorySize,p.memsz.val), (.alignment,p.align.val)]
  fields.foldlM (fun bs (slot, val) => f.put bs f.program pos slot val) out

private def stackHeader (enable : Bool) : ProgramHeader :=
  ⟨PhType.PT_GNU_STACK, if enable then 7 else 6, ⟨0⟩, ⟨0⟩, ⟨0⟩, ⟨0⟩, ⟨0⟩, ⟨1⟩⟩

private def occupied (v : View) : Array Span :=
  #[v.ehdr,v.pht,v.sht] ++
    (v.sections.filter (fun s => s.kind != 0 && s.kind != 8)).map (·.file) ++
    (v.segments.filter (fun p => p.kind != 0)).map (·.file)

private def vacant (ranges : Array Span) (input : ByteArray) (extent : Nat) (gap : Span) : Bool :=
  gap.within extent && !ranges.any (·.overlaps gap) && (gap.bytes input).data.all (· == 0)

/-- Prefer unclaimed bytes inside a compatible existing LOAD's rounded page.
If that family is exhausted, one additional LOAD can cover an EOF table at the
same file-to-address displacement as the image base. Its permissions match
the original table. The file offset clears every rounded source LOAD at the
image-base displacement required by both program-table interpretations. -/
private def stackPlacement (v : View) (bs : ByteArray) (pageSize? : Option Nat)
    (rows : Array ProgramHeader) (enable : Bool) :
    Except String (ProgramTablePlacement.Placement × Nat × Nat × UInt32) := do
  let some (base, page, access) := ProgramTablePlacement.sourceCoordinates rows rows
    v.pht.pos (v.pht.pos + v.pht.len) pageSize? | throw "no unique readable source program-table mapping"
  let ranges := occupied v
  let extent := ranges.foldl (fun n r => if r.len == 0 then n else max n (r.pos+r.len)) 0
  if extent > bs.size then throw "source ELF record outside the file"
  let withStack := rows.push (stackHeader enable)
  let n := withStack.size * v.format.program.size
  for entry in rows.zipIdx do
    if let some p := ProgramTablePlacement.proposeTable withStack n base page access entry then
      if vacant ranges bs extent ⟨p.offset.val,n⟩ then return (p,extent,base,access)
  let imageEnd := rows.foldl (fun n p => if p.type == PhType.PT_LOAD then
    max n (p.vaddr.val + p.memsz.val) else n) base
  let off := roundUp (max extent (imageEnd - base)) page
  -- The in-memory append policy permits two ordinary 2 MiB alignment units,
  -- the input size, or twice the caller's explicit alignment. A huge BSS
  -- or sparse address gap cannot silently turn into an unbounded allocation.
  let budget := max (4 * 1024 * 1024) (max bs.size (2 * pageSize?.getD 0))
  unless off - extent ≤ budget do
    throw "EOF placement exceeds the program-table padding budget"
  let addr := base + off
  let len := n + v.format.program.size
  let limit := 256^v.format.word
  if addr + len > limit || !rows.all (ProgramTablePlacement.pageDisjoint page addr (addr+len)) ||
      rows.any (fun p => p.type == PhType.PT_LOAD && p.vaddr.val > addr) then
    throw "no compact or image-base-compatible EOF placement for the enlarged program table"
  let load : ProgramHeader := ⟨PhType.PT_LOAD,access,⟨off⟩,⟨addr⟩,⟨addr⟩,⟨len⟩,⟨len⟩,⟨page⟩⟩
  let target := retargetPtPhdr (withStack.push load) off addr len
  return (⟨⟨off⟩,target⟩, extent,base,access)

/-- Change the first GNU_STACK's execute bit, reuse a NULL record, or grow
the actual program table while retaining the old payloads and LOAD rights.
The target is interpreted again using the same class-and-order schemas. -/
def View.placeStack (v : View) (input : ByteArray) (enable : Bool) (pageSize? : Option Nat) :
    Except String ByteArray := do
  if v.stack.isSome then return ← v.setStack input enable
  let f := v.format
  let rows := readPrograms v input
  if let some i := rows.findIdx? (·.type == PhType.PT_NULL) then
    let pos := v.pht.pos + i*f.program.size
    let cell : Span := ⟨pos,f.program.size⟩
    unless !v.ehdr.overlaps cell && !v.sht.overlaps cell && v.exclusive cell do
      throw "spare header overlaps another ELF record"
    let out ← putProgram f input pos (stackHeader enable)
    unless (← view out).stack.map (·.flags) == some (if enable then 7 else 6) do
      throw "spare program header readback failed"
    return out
  let (p,extent,base,access) ← stackPlacement v input pageSize? rows enable
  unless p.phdrs.size < 0xffff do throw "too many program headers"
  let limit := 256^f.word
  unless p.phdrs.all (fun h => h.offset.val + h.filesz.val ≤ limit &&
      h.vaddr.val + h.memsz.val ≤ limit && h.paddr.val + h.memsz.val ≤ limit) do
    throw "program segment end exceeds the ELF class width"
  for field in [Slot.phoff, .phnum] do
    let dst := f.header.locate field 0
    unless !v.pht.overlaps dst && !v.sht.overlaps dst && v.exclusive dst do
      throw "program table declaration overlaps another source record"
  let stop := p.offset.val + p.phdrs.size * f.program.size
  let mut out := input.extract 0 extent
  if stop > extent then out := out ++ ⟨Array.replicate (stop - extent) 0⟩
  for h : i in [:p.phdrs.size] do
    out ← putProgram f out (p.offset.val + i*f.program.size) p.phdrs[i]
  out ← f.put out f.header 0 .phoff p.offset.val
  out ← f.put out f.header 0 .phnum p.phdrs.size
  out := out ++ input.extract extent input.size
  let after ← view out
  let actual := readPrograms after out
  unless after.stack.map (·.flags) == some (if enable then 7 else 6) &&
      after.pht == ⟨p.offset.val,p.phdrs.size * f.program.size⟩ &&
      actual.map ProgramHeader.write == p.phdrs.map ProgramHeader.write &&
      actual.any (fun q => q.type == PhType.PT_LOAD && q.flags == access &&
        q.vaddr.val == base + q.offset.val && q.offset.val ≤ p.offset.val &&
        stop ≤ q.offset.val + q.filesz.val) do
    throw "enlarged program table failed stack or readable LOAD interpretation"
  return out

/-- A growing fixed-address executable can gain a lower read-only header page.
Only the two tables in the new prefix use shifted file coordinates. Appending
the entire edited image keeps every original LOAD byte at its old VA, including
the writable DYNAMIC and its protection by GNU_RELRO. -/
def lowerExecHeaders (source edited : ByteArray) (page : Nat) : Option ByteArray := do
  guard (source[16]? == some 2 && source[18]? == some 62)
  let old ← (view source).toOption
  let v ← (view edited).toOption
  let f := v.format
  guard (f == ⟨true,false⟩ && old.format == f && v.objType == 2 &&
    f.field edited f.header 0 .machine == 62 && page ≥ 4096 && page &&& (page-1) == 0)
  let linkedPool (w : View) (bs : ByteArray) := do
    let dyn ← (w.section bs ".dynamic").toOption
    let pool ← w.sections[dyn.link]?
    guard (pool.kind == 3)
    return pool
  let pool ← linkedPool v edited
  let oldFirst ← old.segments.find? (·.kind == 1)
  guard ((← linkedPool old source).file.len < pool.file.len && oldFirst.file.pos == 0 &&
    oldFirst.file.len < pool.file.pos + pool.file.len)
  let rows := readPrograms v edited
  let i ← rows.findIdx? (·.type == PhType.PT_LOAD)
  let first ← rows[i]?
  let base := first.vaddr.val
  guard (first.offset.val == 0 && first.flags == 4 && base % page == 0 &&
    base ≥ 65536 + page && rows.size+1 < 0xffff &&
    rows.all (fun p => p.type != PhType.PT_LOAD || base ≤ p.vaddr.val))
  let #[ph] := rows.filter (·.type == PhType.PT_PHDR) | none
  guard (ph.offset.val == v.pht.pos && ph.filesz.val == v.pht.len && ph.memsz == ph.filesz)
  let atStart := v.pht.pos == f.header.size && ph.vaddr.val == base+v.pht.pos &&
    f.header.size+v.pht.len ≤ first.filesz.val &&
    pool.addr == base+pool.file.pos && pool.file.pos+pool.file.len ≤ first.filesz.val
  unless atStart do
    -- Preserve an already coherent table. Otherwise require that the original
    -- readable table was shared and the edited table has one nominal owner.
    guard (old.pht.pos != v.pht.pos && ph.vaddr.val != base+v.pht.pos)
    let oldRows := readPrograms old source
    let (oldBase,_,_) ← ProgramTablePlacement.sourceCoordinates
      oldRows oldRows old.pht.pos (old.pht.pos+old.pht.len) (some page)
    guard (oldBase == base && old.pht.pos+old.pht.len ≤ oldFirst.file.len)
    let #[owner] := rows.filter (fun p => p.type == PhType.PT_LOAD &&
      p.offset.val ≤ v.pht.pos && v.pht.pos+v.pht.len ≤ p.offset.val+p.filesz.val) | none
    guard (owner.flags &&& 4 != 0 && ph.vaddr.val == owner.vaddr.val + (v.pht.pos-owner.offset.val))
  let len := v.pht.len + f.program.size
  let shoff := f.header.size + len
  guard (shoff ≤ page)
  let alignment := rows.foldl (fun n p => n.lcm (max 1 p.align.val)) 4096
  let step := (List.range v.sections.size).foldl (fun n j =>
    n.lcm (max 1 (f.field edited f.sectionTable (v.sht.pos+j*f.sectionTable.size) .alignment))) alignment
  let shift := roundUp (shoff+v.sht.len) step
  guard (shift ≤ max (2*1024*1024) edited.size)
  let low := base-page
  -- An old declaration may have pointed outside the original image. The
  -- newly readable *page*, including its trailing bytes, must not activate it.
  let window : Span := ⟨low,page⟩
  let clear := fun addr size => !window.overlaps ⟨addr,max 1 size⟩
  guard (clear (f.field edited f.header 0 .entry) 1 &&
    rows.all (fun p => clear p.vaddr.val p.memsz.val) &&
    v.sections.zipIdx.all (fun (s,j) =>
      f.field edited f.sectionTable (v.sht.pos+j*f.sectionTable.size) .flags &&& 2 == 0 ||
        clear s.addr s.file.len))
  let #[dyn] := rows.filter (·.type == PhType.PT_DYNAMIC) | none
  let named ← (v.section edited ".dynamic").toOption
  guard (named.file.pos == dyn.offset.val && named.addr == dyn.vaddr.val &&
    named.file.len ≤ dyn.filesz.val)
  -- A numeric value in the reserved page is conservatively left to the
  -- existing placement, including machine-specific DYNAMIC tags.
  guard ((← (f.rows edited named.file).toOption).all (fun (_,addr) => clear addr 1))
  let hdr : ProgramHeader := ⟨PhType.PT_LOAD,4,⟨0⟩,⟨low⟩,⟨low⟩,⟨shoff⟩,⟨shoff⟩,⟨page⟩⟩
  let kept := rows.map fun p => if p.type == PhType.PT_PHDR then
    {p with offset := ⟨f.header.size⟩, vaddr := ⟨low+f.header.size⟩, paddr := ⟨low+f.header.size⟩, filesz := ⟨len⟩, memsz := ⟨len⟩}
    else if p.offset.val == 0 && p.filesz.val == 0 && p.memsz.val == 0 then p
    else {p with offset := ⟨p.offset.val+shift⟩}
  let placed := kept.extract 0 i ++ #[hdr] ++ kept.extract i kept.size
  let mut headerBytes := (v.ehdr.bytes edited) ++ ⟨Array.replicate (shift-v.ehdr.len) 0⟩
  headerBytes ← (f.put headerBytes f.header 0 .phoff f.header.size).toOption
  headerBytes ← (f.put headerBytes f.header 0 .shoff shoff).toOption
  headerBytes ← (f.put headerBytes f.header 0 .phnum placed.size).toOption
  for h : j in [:placed.size] do
    headerBytes ← (putProgram f headerBytes (f.header.size+j*f.program.size) placed[j]).toOption
  headerBytes := edited.copySlice v.sht.pos headerBytes shoff v.sht.len
  for h : j in [:v.sections.size] do
    let pos := v.sections[j].file.pos
    if pos != 0 || (v.sections[j].kind != 0 && v.sections[j].file.len != 0) then
      headerBytes ← (f.put headerBytes f.sectionTable (shoff+j*f.sectionTable.size) .offset (pos+shift)).toOption
  return headerBytes ++ edited

end Patchelf.Elf.ClassView
