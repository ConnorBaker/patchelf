module

public import Std.Data.ByteSlice
public import Patchelf.Elf.ClassPlacement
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

/-- Closest page below the image outside the elected address ranges.
    After a collision, every closer page intersects that range. Descending
    starts ensure that previously visited ranges stay above the new page. -/
def freeHeaderPage? (base page : Nat) (claims : Array Span) : Option Nat := do
  guard (page != 0 && base % page == 0)
  let sorted := claims.toList.mergeSort (fun left right => decide (right.pos ≤ left.pos))
  let top := sorted.foldl (init := base) fun top claim =>
    if claim.overlaps ⟨top-page,page⟩ then claim.pos / page * page else top
  guard (65536 + page ≤ top)
  return top-page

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
  let #[dyn] := rows.filter (·.type == PhType.PT_DYNAMIC) | none
  let named ← (v.section edited ".dynamic").toOption
  guard (named.file.pos == dyn.offset.val && named.addr == dyn.vaddr.val &&
    named.file.len ≤ dyn.filesz.val)
  -- A numeric value in the reserved page is conservatively left to the
  -- existing placement, including machine-specific DYNAMIC tags.
  let allocations := v.sections.zipIdx.filterMap fun (s,j) =>
    if f.field edited f.sectionTable (v.sht.pos+j*f.sectionTable.size) .flags &&& 2 != 0 then
      some (Span.mk s.addr (max 1 s.file.len)) else none
  let dynClaims := (← (f.rows edited named.file).toOption).map fun (_,addr) => Span.mk addr 1
  let claims := #[Span.mk (f.field edited f.header 0 .entry) 1] ++
    rows.map (fun p => Span.mk p.vaddr.val (max 1 p.memsz.val)) ++ allocations ++ dynClaims
  let low ← freeHeaderPage? base page claims
  guard (!atStart || low == base-page)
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


private def startupRows (v : View) (bs : ByteArray) :=
  (List.range v.segments.size).map fun i => v.format.field bs v.format.program (v.phBase i)

private def startupLoads (rows : List (Slot → Nat)) := rows.filter fun p => p .kind == 1

/-- Each x86-64 consumer must see the file's active table. Distinct physical
    origins can agree. QEMU 8.2.2 uses the lowest 4 KiB-rounded LOAD address. -/
def startupTableOrigins (v : View) (bs : ByteArray) : Option (List Nat) := do
  let rows := startupRows v bs
  let loads := startupLoads rows
  let base ← (loads.map fun p => p .address / 4096 * 4096).min?
  let layers := loads.map (loadPages 4096)
  (phtOrigins v.pht layers [some (base+v.pht.pos), some (mainPhtAddress v.pht loads),
    glibcPhtAddress v.pht rows layers]).toOption

def sharedStartupTable (v : View) (bs : ByteArray) : Bool :=
  (startupTableOrigins v bs).any fun origins =>
    let wanted := bs.toByteSlice v.pht.pos (v.pht.pos+v.pht.len)
    v.pht.len != 0 && v.pht.within bs.size && origins.all fun n =>
      n+v.pht.len ≤ bs.size && bs.toByteSlice n (n+v.pht.len) == wanted

private def fileByteAt (layers : List LoadPages) (bs : ByteArray) (va : Nat) : Option UInt8 :=
  (initialOffset layers bs.size va).toOption.map fun pos => (pos.bind (bs[·]?)).getD 0

/-- A file client observes a relative payload byte; a mapped client observes a VA. -/
private abbrev OffsetClient := Sum Nat Nat

private def offsetClients (layers : List LoadPages) (size : Nat) (word : Span)
    (p : ProgramHeader) : List (Nat × OffsetClient) := Id.run do
  if [PhType.PT_NULL,.PT_LOAD,.PT_PHDR,.PT_DYNAMIC,.PT_INTERP,.PT_GNU_STACK,.PT_GNU_RELRO].contains p.type then return []
  let mut result := []
  for i in [:word.len] do
    let pos := word.pos+i
    if p.offset.val ≤ pos && pos < p.offset.val+p.filesz.val then
      result := (i,.inl (pos-p.offset.val)) :: result
    for l in layers do
      if !l.hasFile || pos < l.fileBase then continue
      let va := l.fileVA.pos+(pos-l.fileBase)
      if l.fileVA.overlaps ⟨va,1⟩ && p.vaddr.val ≤ va && va < p.vaddr.val+p.memsz.val &&
          (initialOffset layers size va).toOption == some (some pos) then result := (i,.inr va) :: result
  return result

private def clientByte (bs : ByteArray) (layers : List LoadPages) (p : ProgramHeader) :
    OffsetClient → Option UInt8
  | .inl k => bs[p.offset.val+k]?
  | .inr va => fileByteAt layers bs va

/-- Match the existing ordinal or a uniquely identifiable transported role. -/
private def findClient (rows : Array ProgramHeader) (pos : Nat) (p : ProgramHeader) :
    Except String ProgramHeader := do
  let same := fun (q : ProgramHeader) => p.type == q.type && p.vaddr == q.vaddr &&
    p.filesz == q.filesz && p.memsz == q.memsz
  if let some q := rows[pos]? then
    if same q then return q
  let #[q] := rows.filter same | throw "missing or ambiguous retained program-table reader"
  return q

/-- Elect both original and proposed header aliases. Original clients outside the
    proposed field must already retain their value; every client inside constrains its bytes. -/
private def phoffReads (old v : View) (input bs : ByteArray) : Except String (List (Nat × UInt8)) := do
  let oldRows := readPrograms old input
  let rows := readPrograms v bs
  let oldLayers := (startupLoads (startupRows old input)).map (loadPages 4096)
  let layers := (startupLoads (startupRows v bs)).map (loadPages 4096)
  let word := v.format.header.locate .phoff 0
  let mut result : List (Nat × UInt8) := []
  for (p,i) in oldRows.zipIdx do
    let reads := offsetClients oldLayers input.size word p
    unless reads.isEmpty do
      let q ← findClient rows i p
      let next := offsetClients layers bs.size word q
      for (_,read) in reads do
        unless next.any (·.2 == read) do
          let some value := clientByte input oldLayers p read | throw "inaccessible retained program-table byte"
          need (clientByte bs layers q read == some value) "transported program-table reader changed"
  for (q,i) in rows.zipIdx do
    let reads := offsetClients layers bs.size word q
    unless reads.isEmpty do
      let p ← findClient oldRows i q
      for (n,read) in reads do
        let some value := clientByte input oldLayers p read | throw "inaccessible retained program-table byte"
        if let some prev := result.lookup n then
          need (prev == value) "incompatible original program-table offset readings"
        else result := (n,value)::result
  return result

def acceptsStartupOffset (reads : List (Nat × UInt8)) (offset : Nat) : Bool :=
  reads.all fun (i,byte) => (offset >>> (8*i)).toUInt8 == byte

/-- Move the file table into a readable affine LOAD's last page. When later
    physical owners start at its end, makeRoom transports those owners first. -/
def tableInLastPage (v : View) (bs : ByteArray) (base page : Nat) (access : UInt32)
    (entry : ProgramHeader × Nat) (header : List (Nat × UInt8)) (retained : ByteArray) : Except String ByteArray := do
  let (owner,index) := entry
  let f := v.format
  need (owner.type == PhType.PT_LOAD && owner.flags == access && owner.filesz == owner.memsz &&
    owner.vaddr.val == base+owner.offset.val) "incompatible table owner"
  let cut := owner.offset.val+owner.filesz.val
  let start := roundUp cut 8
  let endPage := roundUp cut 4096
  need (start+v.pht.len ≤ endPage) "table exceeds its LOAD page"
  let original := readPrograms v bs
  let #[ph] := original.filter (·.type == PhType.PT_PHDR) | throw "no unique program-table declaration"
  need (ph.offset.val == v.pht.pos && ph.filesz.val == v.pht.len && ph.memsz == ph.filesz)
    "program-table declaration has another byte extent"
  let (advance,moved) ← makeRoom v bs bs ⟨cut,endPage-cut⟩ page
  let rows := readPrograms v moved
  let layers := fun w bytes => (startupLoads (startupRows w bytes)).map (loadPages 4096)
  let oldLayers := layers v bs
  let reads := original.filter fun p => p.type != PhType.PT_LOAD && p.type != PhType.PT_PHDR
  -- Search over small table values. File transport is independent of the
  -- chosen eight-byte coordinate and happens once for this source LOAD.
  let mut chosen := none
  for i in [:(endPage-start-v.pht.len)/8+1] do
    let some p := ProgramTablePlacement.proposeTable rows v.pht.len base page access (owner,index) (some (8*i)) | continue
    unless acceptsStartupOffset header p.offset.val do continue
    let mut table := ByteArray.mk (Array.replicate v.pht.len 0)
    for h : j in [:p.phdrs.size] do table ← putProgram f table (j*f.program.size) p.phdrs[j]
    let addr := base+p.offset.val
    if reads.all (fun r => Id.run do
        let lo := max addr r.vaddr.val
        let hi := min (addr+v.pht.len) (r.vaddr.val+r.memsz.val)
        return (List.range (hi-lo)).all fun k =>
          fileByteAt oldLayers retained (lo+k) == table[lo+k-addr]?) then
      chosen := some (p.offset.val,table)
      break
  let some (off,table) := chosen | throw "no compatible program-table interval"
  let mut out ← f.put moved f.header 0 .phoff off
  -- Keep the old table where its original LOAD still exposes it.
  out := bs.copySlice v.pht.pos out v.pht.pos v.pht.len
  if advance != 0 then
    let withinPage := cut % page
    let mut inserted := ByteArray.mk (Array.replicate advance 0)
    inserted := bs.copySlice cut inserted 0 (min (page-withinPage) (bs.size-cut))
    inserted := bs.copySlice (cut-withinPage) inserted (advance-withinPage) withinPage
    out := out.extract 0 cut ++ inserted ++ out.extract cut out.size
  out := table.copySlice 0 out off table.size
  let target ← view out
  need (sharedStartupTable target out) "edited startup table has conflicting byte origins"
  let newLayers := layers target out
  for (ph,i) in original.zipIdx do
    if ph.type == PhType.PT_LOAD || ph.type == PhType.PT_PHDR then continue
    let some a := v.segments[i]? | throw "missing source program"
    let some b := target.segments[i]? | throw "missing target program"
    need (a.file.bytes retained == b.file.bytes out) "table placement changes another program's file bytes"
    let size := ph.memsz.val
    let observed : Span := ⟨ph.vaddr.val,size⟩
    if let some x := pageOrigin oldLayers observed then
      if let some y := pageOrigin newLayers observed then
        if x+size ≤ bs.size && y+size ≤ out.size &&
            retained.toByteSlice x (x+size) == out.toByteSlice y (y+size) then continue
    need (size ≤ 1024*1024 && (List.range size).all (fun k =>
      fileByteAt oldLayers retained (ph.vaddr.val+k) == fileByteAt newLayers out (ph.vaddr.val+k)))
      "table placement changes another program's mapped bytes"
  return out

def retainStartupTable (source edited : ByteArray) (page : Option Nat) : Except String ByteArray := do
  if source == edited || source[18]? != some 62 || source[19]? != some 0 || source[4]? != some 2 || source[5]? != some 1 then return edited
  let .ok old := view source | return edited
  if (old.objType != 2 && old.objType != 3) || !old.segments.any (·.kind == 3) || !sharedStartupTable old source then return edited
  let target ← view edited
  let header ← phoffReads old target source edited
  if sharedStartupTable target edited && acceptsStartupOffset header target.pht.pos then return edited
  let word := target.format.header.locate .phoff 0
  let retained := header.foldl (fun (b : ByteArray) (i,value) => b.set! (word.pos+i) value) edited
  let src := readPrograms old source
  let rows := readPrograms target edited
  let some (base,pg,access) := ProgramTablePlacement.sourceCoordinates src rows old.pht.pos (old.pht.pos+old.pht.len) page
    | throw "no shared startup program table"
  for entry in rows.zipIdx do
    if let .ok bytes := tableInLastPage target edited base pg access entry header retained then return bytes
  throw "no shared startup program table"

end Patchelf.Elf.ClassView
