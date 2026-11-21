import Patchelf.Elf.ClassPlacement
open Patchelf Elf ClassView
namespace Patchelf.Research.FieldFusion.SelectedReference
def originalRoom (v : View) (source target : ByteArray) (area : Span) (page : Nat) :
    Except String (Nat × ByteArray) := do
  let f := v.format
  let sections := v.sections.filter (fun s => s.kind != 8 && s.file.len != 0)
  let headers := #[v.ehdr,v.pht,v.sht]
  for i in [:headers.size] do
    let some h := headers[i]? | throw "header index"
    need (!headers[:i].toArray.any (·.overlaps h) &&
      !sections.any (fun s => h.overlaps s.file)) "overlapping ELF metadata"
  for i in [:sections.size] do
    let some s := sections[i]? | throw "section index"
    need (!sections[:i].toArray.any (fun t => s.file.overlaps t.file)) "overlapping sections"
  let occupied := headers ++ sections.map (·.file) ++ v.segments.map (·.file)
  if area.within source.size && !occupied.any (·.overlaps area) &&
      (area.bytes source).data.all (· == 0) then return (0,target)
  let cut := area.pos
  need (cut ≤ source.size && !occupied.any (fun s => s.pos < cut && cut < s.pos+s.len))
    "insertion splits existing backing"
  let mut alignment := page
  for i in [:v.segments.size] do
    let p := f.field source f.program (v.phBase i)
    if p .offset ≥ cut then alignment := Nat.lcm alignment (max 1 (p .alignment))
  for i in [:v.sections.size] do
    let sh := f.field source f.sectionTable (v.shBase i)
    if sh .offset ≥ cut then alignment := Nat.lcm alignment (max 1 (sh .alignment))
  let advance := Layout.roundUp area.len alignment
  need (advance ≤ 16*1024*1024) "insertion exceeds supported backing budget"
  let mut out := target
  for (slot,origin) in [(Slot.phoff,v.pht.pos),(.shoff,v.sht.pos)] do
    if origin ≥ cut then out ← f.put out f.header 0 slot (origin+advance)
  for i in [:v.segments.size] do
    let base := v.phBase i
    let origin := f.field source f.program base .offset
    if origin ≥ cut then out ← f.put out f.program base .offset (origin+advance)
  for i in [:v.sections.size] do
    let base := v.shBase i
    let origin := f.field source f.sectionTable base .offset
    if origin ≥ cut then out ← f.put out f.sectionTable base .offset (origin+advance)
  return (advance,out)

def originalTransport (v : View) (source out : ByteArray) (moves : Array Move) :
    Except String ByteArray := do
  let mut target := out
  let f := v.format
  for s in v.sections do
    if s.kind == 2 || s.kind == 11 then
      let schema := f.symbol
      need (s.file.len % schema.size == 0) "partial symbol table"
      for i in [:s.file.len/schema.size] do
        let base := s.file.pos+i*schema.size
        let sym := f.field source schema base
        if let some m := moves.find? (fun m => m.index == sym .link) then
          need (sym .value == m.old.addr && sym .fileSize == 0 &&
            sym .info % 16 == 3) "unhandled symbolic reference to moved storage"
          target ← f.put target schema base .value m.addr
  return target

def interpreterMove (v : View) (input : ByteArray) (s : Section) (newInterp : ByteArray)
    (cursor cut virt : Nat) : Except String (Nat × Move) := do
  let f := v.format
  let prog := fun i => f.field input f.program (v.phBase i)
  let pi ← uniqueIndex v.segments (·.kind == 3) "interpreter program"
  let si ← uniqueIndex v.sections (· == s) "interpreter section"
  let ip := prog pi
  need (ip .offset == s.file.pos && ip .address == s.addr && ip .fileSize == s.file.len &&
    ip .memorySize == s.file.len && (ip .physicalAddress == 0 || ip .physicalAddress == ip .address)) "interpreter owners differ"
  let alignment := max 1 (f.field input f.sectionTable (v.shBase si) .alignment)
  let pos := Layout.roundUp cursor alignment
  let addr := virt+pos-cut
  need (addr%alignment == 0 && (ip .alignment ≤ 1 || addr%ip .alignment == pos%ip .alignment))
    "interpreter alignment"
  need (v.exclusive s.file (some s) v.segments[pi]?) "shared old interpreter storage"
  let payload := newInterp.push 0
  return (pi,⟨si,s,⟨pos,payload.size⟩,addr,payload⟩)

def writeMove (v : View) (source target : ByteArray) (m : Move) (pi : Option Nat) :
    Except String ByteArray := do
  let f := v.format
  let mut out := target
  for (slot,value) in [(Slot.offset,m.file.pos),(.address,m.addr),(.fileSize,m.file.len)] do
    out ← f.put out f.sectionTable (v.shBase m.index) slot value
  if let some i := pi then
    let paddr := f.field source f.program (v.phBase i) .physicalAddress
    for (slot,value) in [(Slot.offset,m.file.pos),(.address,m.addr),(.physicalAddress,if paddr == 0 then 0 else m.addr),
        (.fileSize,m.file.len),(.memorySize,m.file.len)] do
      out ← f.put out f.program (v.phBase i) slot value
  return out

def installMoves (base : ByteArray) (cut advance : Nat) (moves : Array Move) : ByteArray := Id.run do
  let mut target := base
  if advance != 0 then
    target := target.extract 0 cut ++ ByteArray.mk (Array.replicate advance 0) ++ target.extract cut target.size
  for m in moves do target := m.payload.copySlice 0 target m.file.pos m.file.len
  return target

def checkTailPages (v : View) (source : ByteArray) (load page : Nat) (virtualArea : Span)
    (virt extra : Nat) : Except String Unit := do
  let prog := fun i => v.format.field source v.format.program (v.phBase i)
  let owner := prog load
  for i in [:v.segments.size] do
    let p := prog i
    if i != load && p .kind == 1 then
      let granule := max page (max (owner .alignment) (p .alignment))
      for g in [page,granule] do
        let lo := p .address / g * g
        let hi := Layout.roundUp (p .address+p .memorySize) g
        need (!virtualArea.overlaps ⟨lo,hi-lo⟩) "rounded LOAD collision"
  need (Layout.roundUp virt page == Layout.roundUp (virt+extra) page)
    "extension crosses a protection page"

def insertDynamicString (input : ByteArray) (text : ByteArray) (tag : Nat) (prepend : Bool)
    (interpreter : Option ByteArray) (pageSize : Nat) (keepOld : Bool) (replacePath : Bool := false)
    (fitted : Option Nat := none) (extendPool : Bool := false) (replaceSoname : Bool := false) (mipsPath : Bool := false) : Except String ByteArray := do
  let v ← view input
  let f := v.format
  let dyn ← v.section input ".dynamic"
  let pool ← v.section input ".dynstr"
  let ds ← uniqueIndex v.sections (· == pool) "dynamic string pool"
  let refs ← v.dynamicStrings input
  let mipsPath := mipsPath && replacePath && (tag == 15 || tag == 29) && !f.wide && f.field input f.header 0 .machine == 8
  if replaceSoname then
    need (tag == 14 && !prepend && !replacePath && fitted.isNone && !extendPool) "invalid SONAME replacement mode"
  if extendPool then
    need (replacePath && (tag == 15 || tag == 29) && !text.isEmpty && interpreter.isNone && fitted.isNone)
      "in-place pool extension requires an existing path"
  if fitted.isSome then
    need (replacePath && !f.wide && !f.msb && f.field input f.header 0 .machine == 3 &&
      interpreter.isNone) "fitted pool replacement requires an i386 path"
  if replacePath then
    need (!prepend && (extendPool || fitted.isSome || mipsPath || appendedPath refs tag text)) "allocating replacement requires an appended path component"
  else if tag != 1 && tag != 14 then
    need (!refs.any (fun (key,_) => key == 15 || key == 29)) "search path already present"
  need (!(v.section input ".note.nixos.ldcache").isOk) "cached input requires cache invalidation"
  if text.isEmpty && tag != 1 && tag != 14 then
    if let some ip := interpreter then
      if !ip.isEmpty then return ← v.setInterpreter input ip
    return input
  need ((← runtimeStrings v input) == refs) "source runtime string meanings differ"
  need (ds == dyn.link && pool.kind == 3 && dyn.kind == 6 &&
    ds != v.names && pool.file.len > 0 && input[pool.file.pos+pool.file.len-1]? == some 0)
    "inconsistent string pool owner"
  -- Match the runtime table and pool against the section view, including the
  -- backing origin. A segment merely containing the same virtual address
  -- range is insufficient.
  let prog := fun i => f.field input f.program (v.phBase i)
  let di ← uniqueIndex v.segments (·.kind == 2) "runtime DYNAMIC"
  let dp := prog di
  need (dp .offset == dyn.file.pos && dp .address == dyn.addr && dp .fileSize == dyn.file.len)
    "runtime and section DYNAMIC differ"
  let indices := v.segments.zipIdx.filterMap fun (p,i) =>
    if p.kind == 1 && pool.addr ≥ prog i .address &&
        pool.addr + pool.file.len ≤ prog i .address + p.file.len &&
        p.file.pos + pool.addr == pool.file.pos + prog i .address then some i else none
  let #[load] := indices | throw "ambiguous mapping of dynamic string pool"
  let owner := prog load
  need (owner .fileSize == owner .memorySize && (owner .flags &&& 6 == 4 || (fitted.isSome && owner .flags == 6)))
    "string-pool LOAD has writable or zero-fill extent"
  let cut := owner .offset + owner .fileSize
  let virt := owner .address + owner .fileSize
  need (v.ehdr.pos+v.ehdr.len ≤ cut && v.pht.pos+v.pht.len ≤ cut) "source PHT must precede insertion"
  let mut cursor := cut
  let mut target := input
  let mut moves : Array Move := #[]
  let mut interpPh : Option Nat := none
  if let some newInterp := interpreter then
    let old ← v.interpreter input
    if !newInterp.isEmpty && newInterp != old then
      let s ← v.section input ".interp"
      if newInterp.size < s.file.len then
        target ← v.setInterpreter target newInterp
      else
        let (pi,m) ← interpreterMove v input s newInterp cursor cut virt
        if !keepOld then
          let erased := ByteArray.mk (Array.replicate s.file.len 0)
          target := erased.copySlice 0 target s.file.pos s.file.len
        moves := moves.push m
        cursor := m.file.pos+m.file.len
        interpPh := some pi
  let align := max 1 (f.field input f.sectionTable (v.shBase ds) .alignment)
  let pos := if extendPool then pool.file.pos else Layout.roundUp cursor align
  let addr := if extendPool then pool.addr else virt+pos-cut
  if extendPool then
    let tail : Span := ⟨pos+pool.file.len,text.size+1⟩
    let va : Span := ⟨addr+pool.file.len,tail.len⟩
    need (tail.pos+tail.len ≤ cut && tail.within input.size && v.exclusive tail &&
      ![v.ehdr,v.pht,v.sht].any (·.overlaps tail) && (tail.bytes input).data.all (· == 0) &&
      !va.overlaps ⟨f.field input f.header 0 .entry,1⟩ &&
      !(v.sections.zipIdx.any fun (s,i) => va.overlaps ⟨s.addr,s.file.len⟩ &&
        f.field input f.sectionTable (v.shBase i) .flags &&& 2 != 0) &&
      (v.segments.zipIdx.all fun (s,i) => i == load || !s.file.overlaps tail) &&
      (← v.backing input va.pos va.len) == tail) "string pool has no vacant mapped tail"
  let strings := pool.file.bytes input
  let (pathIndex,payload) ← match fitted with
    | none => pure (pool.file.len,strings ++ text.push 0)
    | some ix => do
      let some old := (StringTable.mk strings).lookup ix | throw "invalid fitted pool index"
      need (text.size ≤ old.size) "replacement exceeds its fitted slot"
      pure (ix,rewritePathRange strings ix (ix+old.size) text)
  need (addr%align == 0) "string-pool alignment"
  moves := moves.push ⟨ds,pool,⟨pos,payload.size⟩,addr,payload⟩
  let newEnd := pos+payload.size
  let extra := newEnd-cut
  let area : Span := ⟨cut,extra⟩
  let virtualArea : Span := if extendPool then ⟨addr+pool.file.len,text.size+1⟩ else ⟨virt,extra⟩
  need (virt+extra ≤ 256^f.word) "extended LOAD exceeds ELF address space"
  let page := max 1 pageSize
  let (advance,patched) ← originalRoom v input target area page
  if replacePath then
    need ((advance == 0 || mipsPath) && !v.sections.any (fun s => s.kind == 8 && virtualArea.overlaps ⟨s.addr,s.file.len⟩))
      "appended pool requires unowned backing"
  target := patched
  checkTailPages v input load page virtualArea virt extra
  let dynSize := f.dynamic.size
  let count := dyn.file.len/dynSize
  let base := fun i => dyn.file.pos+i*dynSize
  let row := fun i => f.field input f.dynamic (base i)
  let ids := (Array.range count).takeWhile (fun i => row i .tag != 0)
  let stop := ids.size
  let insertionRow ← if replaceSoname then
    let some i := lastTag? ids (fun i => row i .tag) 14 | throw "missing source SONAME"
    pure i
  else if replacePath then
    uniqueIndex ids (fun i => (row i .tag == tag || (mipsPath && (row i .tag == 15 || row i .tag == 29))) && fitted.all (· == row i .value)) "source string row"
  else do
    f.checkSpare input dyn.file stop
    pure (if prepend then 0 else stop)
  if fitted.isSome then need (row insertionRow .value == pathIndex) "fitted row references another string"
  let strtab ← uniqueIndex ids (fun i => row i .tag == 5) "DT_STRTAB"
  let strsz ← uniqueIndex ids (fun i => row i .tag == 10) "DT_STRSZ"
  need (row strtab .value == pool.addr && row strsz .value == pool.file.len)
    "dynamic string extent disagrees with section"
  -- All requests share the same class/endian field locations as their reads.
  for m in moves do
    target ← writeMove v input target m (if m.index == ds then none else interpPh)
  let loadSize := owner .fileSize + extra
  for slot in [Slot.fileSize,.memorySize] do target ← f.put target f.program (v.phBase load) slot loadSize
  if prepend then
    for i in [:stop] do
      target := input.copySlice (base i) target (base (i+1)) dynSize
      if row i .tag == 0x70000035 then
        target ← f.put target f.dynamic (base (i+1)) .value
          ((row i .value + 256^f.word - dynSize) % 256^f.word)
  let moved := fun i => base (i + if prepend then 1 else 0)
  target ← f.put target f.dynamic (moved strtab) .value addr
  target ← f.put target f.dynamic (moved strsz) .value payload.size
  target ← f.put target f.dynamic (base insertionRow) .tag tag
  target ← f.put target f.dynamic (base insertionRow) .value pathIndex
  target ← originalTransport v input target moves
  target := installMoves target cut advance moves
  let checked ← view target
  target ← repairMipsRldMap v input checked target
  let fresh ← checked.dynamicStrings target
  let value ← requestedCString target (pos + pathIndex) text
  let old := if tag == 1 then fitted.bind (StringTable.mk strings).lookup else none
  let expected := if replaceSoname then
                    (setLastString? refs 14 value).getD refs
                  else if mipsPath then refs.map fun (k,s) => if k == 15 || k == 29 then (tag,value) else (k,s)
                  else if replacePath then replacedStrings refs tag old value
                  else if prepend then #[(tag,value)] ++ refs else refs.push (tag,value)
  need (fresh == expected && (← runtimeStrings checked target) == fresh)
    "dynamic readback differs"
  for i in [:v.segments.size] do
    let some old := v.segments[i]? | throw "source segment"
    if old.kind != 0 && old.kind != 1 && old.kind != 2 && old.kind != 3 &&
        old.kind != 6 && old.kind != 0x6474e552 then
      let some new := checked.segments[i]? | throw "target segment"
      need (old.file.bytes input == new.file.bytes target) "retained segment bytes differ"
  if let some path := interpreter then
    if !path.isEmpty then
      let i ← uniqueIndex checked.segments (·.kind == 3) "emitted interpreter"
      let p := f.field target f.program (checked.phBase i)
      let actual ← checked.backing target (p .address) (p .fileSize)
      let wanted := InterpSection.visible path
      need (actual.pos == p .offset && (← checked.kernelInterpreter target) == wanted &&
        (← checked.interpreter target) == wanted) "interpreter readback differs"
  return target

end Patchelf.Research.FieldFusion.SelectedReference
