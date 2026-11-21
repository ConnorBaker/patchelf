module

public import Patchelf.Elf.ClassPages
public import Patchelf.Elf.PathBytes

@[expose] public section
namespace Patchelf.Elf.StoredNeeded
open ClassView

abbrev Words := List (Span × ByteArray)

def oneCopy (dest : ByteArray) (pos : Nat) (b : ByteArray) : ByteArray :=
  b.copySlice 0 dest pos (min b.size (dest.size-pos))

/-- Reverse-order copies implement the first assignment at each byte. -/
def emit (src : ByteArray) (ws : Words) : ByteArray :=
  ws.foldr (fun (s,b) dest => oneCopy dest s.pos b) src

end Patchelf.Elf.StoredNeeded

namespace Patchelf.Elf.ClassView

def uniqueIndex {α} (items : Array α) (p : α → Bool) (role : String) : Except String Nat := do
  let indices := items.zipIdx.filterMap fun (item,i) => if p item then some i else none
  let #[i] := indices | throw s!"expected one {role}"
  return i

/-- A unique numeric coordinate is independent of its position in DYNAMIC. -/
def dynamicValue (rows : Array (Nat × Nat)) (tag : Nat) (role missing : String) : Except String Nat :=
  let _ := missing
  match rows.filter (fun row => row.1 == tag) with
  | #[(_,value)] => .ok value
  | _ => .error s!"expected one {role}"

def need (ok : Bool) (why : String) : Except String Unit :=
  if ok then pure () else throw why

/-- Upstream name sets use unsigned-byte lexicographic order, independently
    of whether a spelling is valid UTF-8. -/
def nameSet (names : List ByteArray) : List ByteArray :=
  names.eraseDups.mergeSort (fun a b => (compare a.data b.data).isLE)

theorem byteArrayLawfulBEq : LawfulBEq ByteArray where
  rfl := by intro a; change (a.data == a.data) = true; exact BEq.rfl
  eq_of_beq := by
    intro a b h
    change (a.data == b.data) = true at h
    cases a with | mk a => cases b with | mk b => exact congrArg ByteArray.mk (eq_of_beq h)

section
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq

/-- Normalization changes representation and order, not the requested names. -/
@[simp] theorem mem_nameSet : name ∈ nameSet names ↔ name ∈ names := by
  simp [nameSet]
end

def View.shBase (v : View) (i : Nat) := v.sht.pos + i*v.format.sectionTable.size
def View.phBase (v : View) (i : Nat) := v.pht.pos + i*v.format.program.size

/-- Resolve a virtual span using indexed fields of the elected program table. -/
def View.backingWith (v : View) (fileSize : Nat) (program : Nat → Slot → Nat)
    (va size : Nat) : Except String Span := do
  let mut origins := #[]
  for i in [:v.segments.size] do
    let p := program i
    if p .kind != 1 then continue
    let covered := va ≥ p .address && va+size ≤ p .address+min (p .fileSize) (p .memorySize)
    if (Span.mk va size).overlaps ⟨p .address,p .memorySize⟩ then
      need covered "partial or zero-fill LOAD backing"
    if covered then
      let file : Span := ⟨p .offset+va-p .address,size⟩
      need (file.within fileSize) "LOAD file backing ends outside the file"
      origins := origins.push file
  let #[origin] := origins | throw "ambiguous or missing LOAD backing"
  return origin

def View.backing (v : View) (bs : ByteArray) (va size : Nat) : Except String Span :=
  v.backingWith bs.size (fun i => v.format.field bs v.format.program (v.phBase i)) va size

/-- Relocation words are interpreted by the ELF class and byte order. Preserve
their ordered wire encodings, including site, symbol index, relocation type and
any explicit addend. Separate roles may legitimately use the same bytes. -/
structure RelocationTable where
  role : Nat
  kind : Nat
  entrySize : Option Nat
  relativeCount : Option Nat
  records : ByteArray
  relativeAddends : Array Nat := #[]
  deriving BEq

def View.linuxI386 (v : View) (bs : ByteArray) : Bool :=
  !v.format.wide && !v.format.msb && v.format.field bs v.format.header 0 .machine == 3 &&
    (bs[7]? == some 0 || bs[7]? == some 3)

/-- The Linux i386 loader maps ELF segment pages in 4 KiB units. This
machine/OS profile is independent of a requested layout alignment. -/
def View.i386Pages (v : View) (bs : ByteArray) : Option (List LoadPages) := do
  let f := v.format
  guard (v.linuxI386 bs)
  let p := fun i => f.field bs f.program (v.phBase i)
  return ((List.range v.segments.size).filter fun i => p i .kind == 1).map fun i => loadPages 4096 (p i)

/-- Offsets of the actual file bytes in a runtime word. A missing offset
denotes a zero-initialized byte in memory. -/
abbrev InitialWord := Array (Option Nat)

def InitialWord.read (word : InitialWord) (bs : ByteArray) : Nat :=
  word.foldr (init := 0) fun off high => high*256 + ((off.bind (bs[·]?)).getD 0).toNat

def initialOffset (layers : List LoadPages) (size addr : Nat) : Except String (Option Nat) := do
  match initialByte layers addr with
  | .missing => throw "inaccessible i386 relocation memory"
  | .zero => return none
  | .file pos =>
    if pos < size then return some pos
    -- The partial last file page is zero-filled; subsequent pages fault.
    need (pos < Layout.roundUp size 4096) "i386 mapping extends past its backing file"
    return none

def relativeOffsets (f : Format) (kind : Nat) (records : ByteArray) : Array Nat := Id.run do
  let mut sites := #[]
  if kind == 17 then
    for i in [:records.size/8] do
      if f.read records (8*i+4) 4 % 256 == 8 then sites := sites.push (f.read records (8*i) 4)
  else if kind == 36 then
    let mut base := 0
    let w := f.word
    for i in [:records.size/w] do
      let entry := f.read records (i*w) w
      if entry%2 == 0 then
        sites := sites.push entry
        base := entry+w
      else
        for bit in [1:8*w] do
          if entry.testBit bit then sites := sites.push (base+(bit-1)*w)
        base := base+(8*w-1)*w
  return sites

def relativeSites (f : Format) (world : Option (List LoadPages)) (bs : ByteArray)
    (kind : Nat) (records : ByteArray) : Except String (Array InitialWord) := do
  let some layers := world | return #[]
  (relativeOffsets f kind records).mapM fun addr => do
    need (addr+4 ≤ 2^32) "overflowing i386 relative relocation site"
    (Array.range 4).mapM fun i => initialOffset layers bs.size (addr+i)

/-- An affine, wholly file-backed interval can be sliced directly. The
i386 fallback interprets each selected byte in the same ordered page image
as the relocation site, including zero-fill and distinct mappings. -/
def View.runtimeOrigin (v : View) (world : Option (List LoadPages)) (bs : ByteArray)
    (addr size : Nat) : Except String Span := do
  if let some layers := world then
    let some off := pageOrigin layers ⟨addr,size⟩ | throw "no single runtime file origin"
    need (off+size ≤ bs.size) "runtime file extent exceeds file size"
    return ⟨off,size⟩
  v.backing bs addr size

def View.runtimeBytes (v : View) (world : Option (List LoadPages)) (bs : ByteArray)
    (addr size : Nat) : Except String ByteArray := do
  match v.runtimeOrigin world bs addr size with
  | .ok area => return area.bytes bs
  | .error why =>
    let some layers := world | throw why
    need (addr+size ≤ 256^v.format.word && size ≤ bs.size) "unsupported i386 runtime extent"
    let mut out := ByteArray.empty
    for i in [:size] do
      let origin ← initialOffset layers bs.size (addr+i)
      out := out.push ((origin.bind (bs[·]?)).getD 0)
    return out

/-- PT_DYNAMIC bounds the scan. Only complete records through the first
DT_NULL are interpreted; trailing partial records and padding have no role. -/
def View.activeRuntimeRows (v : View) (bs : ByteArray) (addr length : Nat)
    (world : Option (List LoadPages) := none) :
    Except String (Array (Nat × Nat)) := do
  let f := v.format
  let stride := f.dynamic.size
  let count := length / stride
  -- The usual single mapping permits the existing dense record interpreter.
  if let .ok area := v.runtimeOrigin world bs addr (count*stride) then return ← f.rows bs area
  let mut rows := #[]
  for i in [:count] do
    let cell ← v.runtimeBytes world bs (addr+i*stride) stride
    let row := f.field cell f.dynamic 0
    let tag := row .tag
    if tag == 0 then return rows
    rows := rows.push (tag,row .value)
  throw "unterminated runtime DYNAMIC"

/-- The active PHT can have two physical origins, for the main executable
and for a glibc-opened object. Both are interpreted in the actual i386 map. -/
def View.i386ProgramRoles (v : View) (bs : ByteArray) (layers : List LoadPages) :
    Except String (List Nat) := do
  let rows := (List.range v.segments.size).map fun i => v.format.field bs v.format.program (v.phBase i)
  let loads := rows.filter fun p => p .kind == 1
  need (loads.all fun p => p .address%4096 == p .offset%4096) "incongruent i386 LOAD pages"
  let main := mainPhtAddress v.pht loads
  let origins ← phtOrigins v.pht layers [some main,glibcPhtAddress v.pht rows layers]
  need (origins.all (fun pos => pos+v.pht.len ≤ bs.size)) "elected runtime program table outside file"
  return origins

def View.i386ProgramOrigins (v : View) (bs : ByteArray) (layers : List LoadPages) :=
  List.eraseDups <$> v.i386ProgramRoles bs layers

/-- PT_DYNAMIC declarations in the selected program table, in table order. -/
def View.dynamicExtents (v : View) (bs : ByteArray) (origin : Nat) : Array Span :=
  (Array.range v.segments.size).filterMap fun i =>
    let row := v.format.field bs v.format.program (origin+i*v.format.program.size)
    if row .kind == 2 then some ⟨row .address,row .fileSize⟩ else none

def View.readDynamicExtent (v : View) (bs : ByteArray) (world : Option (List LoadPages))
    (extents : Array Span) (ambiguous : String) : Except String (Nat × Array (Nat × Nat)) := do
  let #[d] := extents | throw ambiguous
  return (d.pos,← v.activeRuntimeRows bs d.pos d.len world)

/-- Interpret the selected program table through the actual page map. -/
def View.mappedDynamic (v : View) (bs : ByteArray) (layers : List LoadPages) (origin : Nat) :=
  v.readDynamicExtent bs (some layers) (v.dynamicExtents bs origin) "expected one runtime DYNAMIC"

def View.mappedPool (v : View) (bs : ByteArray) (layers : List LoadPages) (rows : Array (Nat × Nat)) :
    Except String (Nat × ByteArray) := do
  let coord := fun tag => dynamicValue rows tag "runtime string-table coordinate" "missing tag"
  let addr ← coord 5
  let pool ← v.runtimeBytes (some layers) bs addr (← coord 10)
  return (addr,pool)

def View.mappedStringTable (v : View) (bs : ByteArray) (layers : List LoadPages) (origin : Nat) :
    Except String (Array (Nat × Nat) × Nat × ByteArray) := do
  let (_,rows) ← v.mappedDynamic bs layers origin
  return (rows,← v.mappedPool bs layers rows)

structure DynamicStringRole where
  table : Span
  rows : Array (Nat × Nat)
  pool : Span

def View.directStringRole (v : View) (bs : ByteArray) (originError coordinate missing : String) :
    Except String DynamicStringRole := do
  let i ← uniqueIndex v.segments (·.kind == 2) "runtime DYNAMIC"
  let p := v.format.field bs v.format.program (v.phBase i)
  let table ← v.backing bs (p .address) (p .fileSize)
  need (table.pos == p .offset) originError
  let rows ← v.format.rows bs table
  let select := fun tag => dynamicValue rows tag coordinate missing
  return ⟨table,rows,← v.backing bs (← select 5) (← select 10)⟩

def View.mappedRefs (v : View) (bs : ByteArray) (layers : List LoadPages) (origin : Nat) := do
  let (rows,_,pool) ← v.mappedStringTable bs layers origin
  refStrings pool rows

def runtimeStrings (v : View) (bs : ByteArray) : Except String (Array (Nat × ByteArray)) := do
  if let some layers := v.i386Pages bs then
    let origins ← v.i386ProgramOrigins bs layers
    let views ← origins.mapM (v.mappedRefs bs layers)
    let some refs := views.head? | throw "no runtime program table"
    need (views.all (· == refs)) "loader contexts disagree on dynamic strings"
    return refs
  let r ← v.directStringRole bs "DYNAMIC runtime mapping differs from its file origin" "runtime string-table coordinate" "missing tag"
  refStrings (r.pool.bytes bs) r.rows

/-- One linked table, followed by the executable and opened-object tables in
fixed role order. Coincident physical origins still denote two consumers. -/
def View.stringRoles (v : View) (bs : ByteArray) : Except String (List (Array (Nat × ByteArray))) := do
  let linked ← v.dynamicStrings bs
  let some layers := v.i386Pages bs | return [linked, ← runtimeStrings v bs]
  let roles ← v.i386ProgramRoles bs layers
  let mapped ← roles.mapM (v.mappedRefs bs layers)
  return linked :: mapped

def pathTag (tag : Nat) := tag == 15 || tag == 29

def setPathRefs (tag : Nat) (name : Option α) (refs : Array (Nat × α)) :=
  refs.map fun (k,s) => if pathTag k then (tag,name.getD s) else (k,s)

/-- Compare each source role with its own resulting search path and retained names. -/
def checkPathRoleRequest (before after : List (Array (Nat × ByteArray)))
    (requested : Option (Nat × ByteArray)) (names : List (ByteArray × ByteArray)) : Except String Unit := do
  let kept := fun (rows : Array (Nat × ByteArray)) => rows.filter (fun (k,_) => !pathTag k)
  let paths := fun (rows : Array (Nat × ByteArray)) => rows.filter (fun (k,_) => pathTag k)
  need (before.length == after.length && (before.zip after).all fun (old,new) =>
    let expected := (kept old).map fun (k,name) => (k, if k == 1 then (names.reverse.lookup name).getD name else name)
    let wanted := match requested with
      | none => #[]
      | some (tag,text) => if text.isEmpty && (paths old).isEmpty then #[]
        else #[(tag,(StringTable.findNullFrom text 0 0).getD text)]
    kept new == expected && paths new == wanted) "published dynamic strings differ from their role requests"

/-- Set or remove the path while retaining each role’s ordered nonpath names,
including simultaneous dependency replacements. -/
def checkPathStringRoles (src dst : ByteArray) (requested : Option (Nat × ByteArray))
    (names : List (ByteArray × ByteArray)) : Except String Unit := do
  if src[4]? != some 1 || src[5]? != some 1 then return
  let v ← view src
  unless (v.i386Pages src).isSome do return
  let before ← v.stringRoles src
  let after ← (← view dst).stringRoles dst
  checkPathRoleRequest before after requested names

def checkSetStringRoles (src dst text : ByteArray) (tag : Nat) (names : List (ByteArray × ByteArray)) :=
  checkPathStringRoles src dst (some (tag,text)) names

/-- A path edit has both a linked-section consumer and runtime consumers. -/
def agreeI386Projection (bs : ByteArray) (project : Array (Nat × ByteArray) → Array (Nat × ByteArray)) :
    Except String Unit := do
  if bs[4]? != some 1 || bs[5]? != some 1 then return
  let v ← view bs
  let some layers := v.i386Pages bs | return
  let linked := project (← v.dynamicStrings bs)
  for origin in ← v.i386ProgramOrigins bs layers do
    need (project (← v.mappedRefs bs layers origin) == linked) "section and mapped dynamic strings differ"

def agreeI386Strings (bs : ByteArray) := agreeI386Projection bs id

/-- Set and remove forget the prior paths. The source retains the ordered
reference meanings for other enrolled dynamic tags. -/
def agreeI386RetainedStrings (bs : ByteArray) := agreeI386Projection bs fun rows =>
  rows.filter fun (k,_) => k != 15 && k != 29

/-- A role decodes relocation records and operands through its elected DYNAMIC. -/
def View.observeRelocationRows (v : View) (bs : ByteArray) (world : Option (List LoadPages))
    (rows : Array (Nat × Nat)) (observe : Format → Nat → RelocationTable → Array InitialWord → α) (readSites : Bool := true) :
    Except String (Array α) := do
  let f := v.format
  let mut result := #[]
  let field := fun tag => do
    match rows.filter (·.1 == tag) with
    | #[] => pure none
    | #[(_,x)] => pure (some x)
    | _ => throw "ambiguous runtime relocation coordinate"
  let required := fun tag => do
    let some x ← field tag | throw "missing runtime relocation coordinate"
    return x
  for (tag,lenTag) in [(7,8),(17,18),(23,2),(36,35)] do
    let some addr ← field tag | continue
    let size ← required lenTag
    let kind ← if tag == 23 then required 20 else pure tag
    need (tag != 23 || kind == 7 || kind == 17) "unknown PLT relocation encoding"
    -- RELR packs an address or a bitmap into one word. REL has two words
    -- and RELA also carries its explicit addend.
    let stride := f.word * (if kind == 36 then 1 else if kind == 7 then 3 else 2)
    let entry ← field (if kind == 36 then 37 else if kind == 7 then 9 else 19)
    let count ← if tag == 23 || tag == 36 then pure none else field (if kind == 7 then 0x6ffffff9 else 0x6ffffffa)
    need (entry.all (· == stride) && size % stride == 0 && count.all (· ≤ size/stride))
      "invalid runtime relocation extent"
    let records ← if size == 0 then pure ByteArray.empty else v.runtimeBytes world bs addr size
    if kind == 36 then
      need (entry == some f.word && (size == 0 || f.read records 0 f.word % 2 == 0))
        "RELR needs a native word entry size and an initial address"
    let sites ← if readSites then relativeSites f world bs kind records else pure #[]
    let addends := sites.map (·.read bs)
    result := result.push (observe f addr ⟨tag, kind, entry, count, records, addends⟩ sites)
  return result

/-- The main executable and the opened-object loader keep their own relocation
    observations even when their program tables currently occupy the same bytes. -/
def relocationViews (bs : ByteArray) (programs : View → ByteArray → List LoadPages → Except String (List Nat))
    (observe : Format → Nat → RelocationTable → Array InitialWord → α) :
    Except String (Format × List (Array α)) := do
  let v ← view bs
  let world := v.i386Pages bs
  let origins ← match world with
    | none => pure [v.pht.pos]
    | some layers =>
      match programs v bs layers with
      | .ok origins => pure origins
      | .error why =>
        -- Without an interpreter, PT_DYNAMIC or PT_PHDR, a fixed executable
        -- can put every LOAD after the header table. The main PHT address is
        -- then unmapped zero and the opened-object selector uses the file copy.
        let static := v.format.field bs v.format.header 0 .kind == 2 &&
          v.segments.all (fun p => p.kind != 2 && p.kind != 3 && p.kind != 6) &&
          layers.all (fun l => v.pht.pos+v.pht.len ≤ l.fileBase && l.fileVA.pos != 0)
        if static then pure [v.pht.pos,v.pht.pos] else throw why
  let groups ← origins.mapM fun origin => do
    let extents := v.dynamicExtents bs origin
    if extents.all (·.len == 0) then return #[]
    let (_,rows) ← v.readDynamicExtent bs world extents "ambiguous runtime DYNAMIC"
    v.observeRelocationRows bs world rows observe
  return (v.format,groups)

def observeRelocationSites (bs : ByteArray) (observe : Format → Nat → RelocationTable → Array InitialWord → α) :
    Except String (Format × Array α) := do
  let (f,groups) ← relocationViews bs View.i386ProgramOrigins observe
  return (f,groups.toArray.flatten)

def observeRuntimeRelocations (bs : ByteArray) (observe : Format → Nat → RelocationTable → α) :
    Except String (Format × Array α) := observeRelocationSites bs fun f a t _ => observe f a t

def runtimeRelocations (bs : ByteArray) : Except String (Format × Array RelocationTable) :=
  observeRuntimeRelocations bs (fun _ _ t => t)

def retainRuntimeRelocations (src dst : ByteArray) : Except String Unit := do
  if src == dst then return
  let sample := fun bs => relocationViews bs View.i386ProgramRoles fun f addr table _ =>
    (table, table.records.isEmpty || addr % f.word == 0)
  let (sf,old) ← sample src
  let (tf,new) ← sample dst
  let tables := fun (roles : List (Array (RelocationTable × Bool))) => roles.map (·.map Prod.fst)
  need (sf == tf && tables old == tables new) "path edit changes runtime relocations"
  need ((old.zip new).all fun (xs,ys) => (xs.zip ys).all fun (s,t) => !s.2 || t.2)
    "path edit misaligns a runtime relocation table"

/-- A pointer-sized loader write needs one complete writable memory owner;
    its destination may be zero-fill storage. -/
def View.writablePointer (v : View) (bs : ByteArray) (address : Nat) : Bool := Id.run do
  let f := v.format
  if address+f.word > 256^f.word then return false
  let mut owners := 0
  for i in [:v.segments.size] do
    let p := f.field bs f.program (v.phBase i)
    if p .kind == 1 && (Span.mk address f.word).overlaps ⟨p .address,p .memorySize⟩ then
      if !(p .address ≤ address && address+f.word ≤ p .address+p .memorySize &&
          p .flags &&& 2 == 2) then return false
      owners := owners+1
  return owners == 1

/-- The MIPS loader writes the debugger pointer at the source slot's VA plus
    its relative value. Re-encode that destination at the emitted slot. -/
def repairMipsRldMap (before : View) (source : ByteArray) (v : View)
    (input : ByteArray) : Except String ByteArray := do
  let f := v.format
  if f.field input f.header 0 .machine != 8 then return input
  let oldDyn ← before.section source ".dynamic"
  let oldRows ← f.rows source oldDyn.file
  if !oldRows.any (fun (tag,_) => tag == 0x70000035) then return input
  let oldIndex ← uniqueIndex oldRows (fun (tag,_) => tag == 0x70000035) "MIPS relative debug pointer"
  let some (_,relative) := oldRows[oldIndex]? | throw "dynamic row index"
  let referent := (oldDyn.addr+oldIndex*f.dynamic.size+relative) % 256^f.word
  need (before.writablePointer source referent && v.writablePointer input referent)
    "MIPS debug pointer lacks a unique writable memory owner"
  let dyn ← v.section input ".dynamic"
  let rows ← f.rows input dyn.file
  let i ← uniqueIndex rows (fun (tag,_) => tag == 0x70000035) "MIPS relative debug pointer"
  let value := (referent+256^f.word-(dyn.addr+i*f.dynamic.size)%256^f.word) % 256^f.word
  f.put input f.dynamic (dyn.file.pos+i*f.dynamic.size) .value value

structure Move where
  index : Nat
  old : Section
  file : Span
  addr : Nat
  payload : ByteArray

/-- A counted argument file may include bytes beyond the first NUL. The
    command copies the full payload; an ELF string reference observes its prefix. -/
def requestedCString (target : ByteArray) (offset : Nat) (text : ByteArray) : Except String ByteArray := do
  let some visible := StringTable.findNullFrom text 0 0 | return text
  need (target.extract offset (offset + text.size + 1) == text.push 0) "counted string payload differs"
  return visible

/-- The same ELF32/64 symbol record order supplies the owner, value, kind
    and size for transporting symbolic references to moved sections. -/
def Format.symbol (f : Format) : Schema :=
  let w := f.word
  if f.wide then [(.name,4),(.info,1),(.flags,1),(.link,2),(.value,w),(.fileSize,w)]
  else [(.name,4),(.value,w),(.fileSize,w),(.info,1),(.flags,1),(.link,2)]

open StoredNeeded in
def ownerWord (f : Format) (size : Nat) (acc : Words) (s : Schema) (base : Nat) (slot : Slot)
    (value : Nat) : Except String Words :=
  let w := s.locate slot base
  if 0<w.len ∧ w.pos+w.len≤size ∧ value<256^w.len then
    .ok ((w,⟨Array.ofFn (fun i : Fin w.len => (value >>> (8*f.digit w.len i.val)).toUInt8)⟩)::acc)
  else .error s!"value or location out of range for {repr slot}"
open StoredNeeded in
def ownerWords (v : View) (source : ByteArray) (size : Nat) (moves : Array Move) :
    Except String Words := do
  let mut target : Words := []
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
          target ← ownerWord f size target schema base .value m.addr
  return target

open StoredNeeded in
def transportOwners (v : View) (source out : ByteArray) (moves : Array Move) : Except String ByteArray := do
  return emit out (← ownerWords v source out.size moves)

/-- Compute the file-coordinate transport before copying any bytes. Retain
    source LOAD and section congruences by shifting every later origin by a
    multiple of its alignment, including the requested mapping page size. -/
def makeRoom (v : View) (source target : ByteArray) (area : Span) (page : Nat) :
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

/-- Both compound and standalone edits relocate precisely the named section and its
    agreeing interpreter segment, using the same file and virtual coordinates. -/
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

/-- Relocate only the interpreter at its mapped LOAD tail. All other DYNAMIC
    bytes and string pools retain their storage or their transported file origin. -/
def growInterpreter (v : View) (source path : ByteArray) (pageSize : Nat) (keepOld : Bool) :
    Except String ByteArray := do
  let s ← v.section source ".interp"
  need (s.kind == 1 && s.file.len ≤ path.size && !path.isEmpty) "interpreter does not need growth"
  let f := v.format
  let row := fun i => f.field source f.program (v.phBase i)
  let load ← uniqueIndex (Array.range v.segments.size) (fun i =>
    let p := row i
    p .kind == 1 && p .offset ≤ s.file.pos && s.file.pos+s.file.len ≤ p .offset+p .fileSize &&
      p .address+s.file.pos == s.addr+p .offset) "interpreter LOAD"
  let owner := row load
  need (owner .fileSize == owner .memorySize && owner .flags &&& 6 == 4) "interpreter LOAD extent or access"
  let cut := owner .offset+owner .fileSize
  let virt := owner .address+owner .fileSize
  let (pi,m) ← interpreterMove v source s path cut cut virt
  let extra := m.file.pos+m.file.len-cut
  let va : Span := ⟨virt,extra⟩
  need (virt+extra ≤ 256^f.word && v.pht.pos+v.pht.len ≤ cut && v.ehdr.pos+v.ehdr.len ≤ cut &&
    !v.sections.any (fun q => q.kind == 8 && va.overlaps ⟨q.addr,q.file.len⟩)) "interpreter tail exceeds available storage"
  for (other,i) in v.segments.zipIdx do
    if i != pi && other.kind != 0 && other.kind != 1 then
      let observed : Span := ⟨row i .address,row i .memorySize⟩
      need (!observed.overlaps va && (keepOld || !observed.overlaps ⟨s.addr,s.file.len⟩))
        "interpreter move overlaps another program in memory"
  let page := max 1 pageSize
  checkTailPages v source load page va virt extra
  let erased := if keepOld then source else
    (ByteArray.mk (Array.replicate s.file.len 0)).copySlice 0 source s.file.pos s.file.len
  let (advance,base) ← makeRoom v source erased ⟨cut,extra⟩ page
  let mut out ← writeMove v source base m (some pi)
  for slot in [Slot.fileSize,.memorySize] do
    out ← f.put out f.program (v.phBase load) slot (owner .fileSize+extra)
  out ← transportOwners v source out #[m]
  out := installMoves out cut advance #[m]
  let fresh ← view out
  let p := fun i => f.field out f.program (fresh.phBase i)
  let rows := (List.range fresh.segments.size).map p
  let layers := (rows.filter fun r => r .kind == 1).map (loadPages page)
  need (p pi .address == m.addr && pageOrigin layers ⟨m.addr,m.file.len⟩ == some m.file.pos &&
    (← fresh.backing out m.addr m.file.len) == m.file && m.file.bytes out == path.push 0 &&
    (← fresh.kernelInterpreter out) == InterpSection.visible path &&
    (← fresh.interpreter out) == InterpSection.visible path) "inconsistent grown interpreter"
  for (other,i) in v.segments.zipIdx do
    if i != pi && other.kind != 1 && !(other.kind == 6 && other.file == v.pht) then
      let some target := fresh.segments[i]? | throw "missing retained program"
      need (other.file.within source.size && target.file.within out.size &&
        other.file.bytes source == target.file.bytes out) "interpreter edit changes another program payload"
  return out

/-- Append a live row at the first terminator while retaining a second
    physical terminator with the same residual value. -/
def Format.checkSpare (f : Format) (source : ByteArray) (table : Span) (index : Nat) :
    Except String Unit := do
  let row := fun i => f.field source f.dynamic (table.pos+i*f.dynamic.size)
  need (index+1 < table.len/f.dynamic.size && row index .tag == 0 &&
    row index .value == 0 && row (index+1) .tag == 0 && row (index+1) .value == 0)
    "missing spare dynamic row"

def appendedPath (refs : Array (Nat × ByteArray)) (tag : Nat) (text : ByteArray) : Bool :=
  match refs.filter (fun (t,_) => t == 15 || t == 29) with
  | #[(oldTag,old)] => oldTag == tag && text.extract 0 (old.size+1) == old.push 58
  | _ => false

/-- A dependency request selects occurrences of its source spelling. A search
    path selects its tag, including when the new spelling is empty. -/
def replacedStrings (refs : Array (Nat × ByteArray)) (tag : Nat) (old : Option ByteArray)
    (value : ByteArray) := refs.map fun (k,s) =>
  (k,if k == tag && old.all (· == s) then value else s)

/-- The final matching row determines a singleton dynamic tag's effective value. -/
def lastTag? (rows : Array α) (key : α → Nat) (tag : Nat) := rows.findRev? (fun row => key row == tag)

def setLastString? (rows : Array (Nat × ByteArray)) (tag : Nat) (value : ByteArray) :=
  (lastTag? (Array.range rows.size) (fun i => rows[i]!.1) tag).map fun i => rows.setIfInBounds i (tag,value)

/-- Insert a dynamic string reference using a spare DYNAMIC row and a mapped
    extension of its source string pool's LOAD. Original pool indices and
    contents survive, including suffix aliases. Rehomed section symbols
    follow their owning section. An interpreter may share this allocation. -/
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
  let (advance,patched) ← makeRoom v input target area page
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
  target ← transportOwners v input target moves
  target := installMoves target cut advance moves
  let checked ← view target
  target ← repairMipsRldMap v input checked target
  let fresh ← checked.dynamicStrings target
  let value ← requestedCString target (pos + pathIndex) text
  let old := if tag == 1 then fitted.bind (StringTable.mk strings).lookup else none
  let expected := if replaceSoname then
                    (setLastString? refs 14 value).getD refs
                  else if mipsPath then setPathRefs tag (some value) refs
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

/-- The existing path entrypoint specializes the shared string-row insertion. -/
def insertPath (input : ByteArray) (text : ByteArray) (force : Bool)
    (interpreter : Option ByteArray) (pageSize : Nat) (keepOld : Bool) : Except String ByteArray :=
  insertDynamicString input text (if force then 15 else 29) false interpreter pageSize keepOld

end Patchelf.Elf.ClassView
