module

public import Patchelf.Elf.StoredDynamicCapacity
public import Patchelf.Elf.PathIndexAssignments
public import Patchelf.Elf.Ops.ReplacePath
public import Patchelf.Elf.MipsRuntime

@[expose] public section
namespace Patchelf.Elf.ClassView

/-- A one-symbol SysV or GNU hash has no reachable symbol when its declared
    bucket words are zero. The caller elects and bounds the actual hash bytes. -/
def emptySymbolHash (f : Format) (tag : Nat) (word : Nat → Nat)
    (read : Nat → Except String ByteArray) : Except String Unit := do
  need (word 0 > 0 && word 4 == 1 && (tag == 4 || word 8 > 0)) "unsupported empty hash table"
  let buckets := if tag == 4 then 8 else 16 + f.word * word 8
  let extent := buckets + 4*(word 0 + if tag == 4 then 1 else 0)
  let area ← read extent
  need ((area.extract buckets extent).data.all (· == 0)) "runtime hash selects a dynamic symbol"

/-- The supported executable has no exported or imported dynamic symbols.
    Establish that both actual hash selectors advertise empty buckets,
    independently of the section extent. Keep other named symbol data. -/
def retainedPathStorage (v w : View) (src dst : ByteArray) : Except String Unit := do
  let f := v.format
  let dyn ← v.section src ".dynamic"
  let active ← f.rows src dyn.file
  let keep := fun (addr len : Nat) => do
    let old ← v.backing src addr len
    let new ← w.backing dst addr len
    need (old.bytes src == new.bytes dst) "retained mapped bytes changed"
    return old.bytes src
  let syms ← versionDefinitionTagValue active 6
  let ix ← uniqueIndex v.sections (·.kind == 11) "dynamic symbol table"
  let some table := v.sections[ix]? | throw "missing dynamic symbol table"
  need (table.link == dyn.link && table.addr == syms && table.file.len == f.symbol.size &&
    (← versionDefinitionTagValue active 11) == f.symbol.size &&
    (← v.backing src syms f.symbol.size) == table.file &&
    (← keep syms f.symbol.size).data.all (· == 0)) "path growth requires only the null dynamic symbol"
  for (tag,val) in active do
    if tag == 4 || tag == 0x6ffffef5 then
      let hdr ← v.backing src val (if tag == 4 then 8 else 16)
      let get := fun n => f.read src (hdr.pos+n) 4
      emptySymbolHash f tag get (keep val)
    else
      need ([1,5,6,10,11,14,15,29,30,0x6ffffffb].contains tag ||
        (tag == 21 && val == 0) ||
        (!f.wide && !f.msb && f.field src f.header 0 .machine == 3 &&
          [17,18,19,35,36,37,0x6ffffffa].contains tag) ||
        (tag == 0x70000003 && f.field src f.header 0 .machine == 21))
        "uninterpreted source dynamic role in path growth"
  for s in v.sections do
    if s.kind == 2 || s.kind == 11 then
      for i in [:s.file.len/f.symbol.size] do
        let sym := f.field src f.symbol (s.file.pos+i*f.symbol.size)
        let kind := sym .info % 16
        if sym .link != 0 && kind != 3 && kind != 4 && kind != 6 then
          let addr := sym .value
          let len := max 1 (sym .fileSize)
          if sym .fileSize > 0 || (v.backing src addr len).isOk then
            discard <| keep addr len

/-- For a separately backed copy of the source pool, update only the elected
string. The extra physical window must belong to no declared section or
non-LOAD segment, and cannot alias a different virtual mapping. -/
def mirrorPath (v : View) (source ordinary text pool : ByteArray) (rows : Array (Nat × Nat))
    (window : Span) (index : Nat) (layers : List LoadPages) (origins : List Nat)
    (needed : Option ByteArray := none) : Except String ByteArray := do
  let mut out := ordinary
  for origin in origins do
    let (active,addr,strings) ← v.mappedStringTable source layers origin
    need (active == rows) "distinct runtime DYNAMIC rows require another placement"
    let va := addr+index
    let field ← v.runtimeOrigin (some layers) source va window.len
    if strings != pool then
      -- The section occurrence may already have the requested spelling while
      -- a mapped copy at the same index still has the dependency to replace.
      let some name := needed | throw "distinct runtime string ownership requires another placement"
      need (name.size == text.size && window.len == name.size+1 &&
        (StringTable.mk strings).lookup index == some name &&
        (StringTable.mk pool).lookup index == some text &&
        rewritePathRange strings index (index+name.size) text == pool)
        "runtime dependency differs outside its requested spelling"
      let f := v.format
      let syms ← v.section source ".dynsym"
      let hash ← v.runtimeBytes (some layers) source (← versionDefinitionTagValue active 4) 8
      need ((← versionDefinitionTagValue active 6) == syms.addr &&
        (← versionDefinitionTagValue active 11) == f.symbol.size &&
        f.read hash 4 4 * f.symbol.size == syms.file.len &&
        !active.any (fun (k,_) => verdefTag k || k == 0x6ffffffe))
        "different runtime symbol or version ownership"
      for (tag,kind) in [(4,5),(0x6ffffef5,0x6ffffff6),(6,11)] do
        if active.any (·.1 == tag) then
          let ptr ← versionDefinitionTagValue active tag
          let ix ← uniqueIndex v.sections (fun s => s.kind == kind && s.addr == ptr) "runtime lookup table"
          let some table := v.sections[ix]? | throw "lookup table section"
          let used ← v.runtimeOrigin (some layers) source ptr table.file.len
          need (!field.overlaps used && used.bytes source == table.file.bytes source) "runtime lookup table differs"
    if field == window then continue
    let edited := rewritePathRange out field.pos (field.pos+field.len-1) text
    if field.bytes out == field.bytes edited then continue
    let mut owner := none
    if !v.exclusive field && needed.isSome then
      let f := v.format
      let si ← uniqueIndex v.sections (fun s => s.kind == 3 && s.file.overlaps field) "overlapping string table"
      let some tab := v.sections[si]? | throw "string table section"
      need (si != v.names && f.field source f.sectionTable (v.shBase si) .flags &&& 2 == 0 &&
        tab.file.pos ≤ field.pos && field.pos+field.len ≤ tab.file.pos+tab.file.len)
        "runtime dependency overlaps an allocated or section-name table"
      let before := StringTable.mk (tab.file.bytes source)
      let after := StringTable.mk (tab.file.bytes edited)
      for sym in v.sections.filter (·.link == si) do
        need (sym.kind == 2 && sym.file.len % f.symbol.size == 0) "unknown linked string-table consumer"
        for j in [:sym.file.len/f.symbol.size] do
          let ix := f.field source f.symbol (sym.file.pos+j*f.symbol.size) .name
          let some old := before.lookup ix | throw "invalid static symbol name"
          need (after.lookup ix == some old) "runtime dependency overlaps a live static name"
      owner := some tab
    need (!field.overlaps window && !field.overlaps v.ehdr && !field.overlaps v.sht &&
      origins.all (fun p => !field.overlaps ⟨p,v.pht.len⟩) && v.exclusive field owner &&
      layers.all (fun l => !field.overlaps ⟨l.fileBase,l.fileVA.len⟩ ||
        l.fileVA.pos+field.pos == va+l.fileBase)) "runtime path overlaps retained data"
    out := edited
  retainRuntimeRelocations source out
  return out

def stringRow (rows : Array (Nat × Nat)) (pool : StringTable) (needed : Option ByteArray) :=
  match needed with
  | none => uniqueIndex rows (fun (k,_) => k == 15 || k == 29) "active search path"
  | some name => uniqueIndex rows (fun (k,ix) => k == 1 && pool.lookup ix == some name) "matching dependency"

/-- A role without the old dependency can already name the replacement. -/
def replacementRow (rows : Array (Nat × Nat)) (pool : StringTable)
    (needed : Option ByteArray) (text : ByteArray) : Except String Nat := do
  match stringRow rows pool needed with
  | .ok i => return i
  | .error why =>
    if needed.isSome then
      if let .ok i := stringRow rows pool (some text) then return i
    throw why

def View.dynamicFieldAllowed (v : View) (dyn : Section) (origins : List Nat)
    (nominal : Bool) (s : Span) : Bool :=
  !s.overlaps v.ehdr && !s.overlaps v.pht && !s.overlaps v.sht &&
      origins.all (fun p => !s.overlaps ⟨p,v.pht.len⟩) &&
      v.sections.all (fun sec => (nominal && sec == dyn) || sec.kind == 8 || !s.overlaps sec.file) &&
      v.segments.all (fun p => p.kind == 1 || p.kind == 0x6474e552 || !s.overlaps p.file ||
        (nominal && p.kind == 2 && p.file.pos == dyn.file.pos && s.pos+s.len ≤ p.file.pos+p.file.len))

def storedPathIndices (v : View) (src text : ByteArray) (tag : Nat) (dyn : Section)
    (linked : Option PathIndex) (layers : List LoadPages) (origins : List Nat)
    (needed : Option ByteArray := none) (linkedTag : Option Span := none) (frame : List Span := []) (goals : Array ByteArray := #[]) (enabled : Array Bool := #[]) : Except String (Option (ByteArray × Nat)) := do
  let f := v.format
  let mut sites := linked.toArray
  let mut tags := linkedTag.toList.map fun s => (s,f.read src s.pos s.len)
  for (origin,r) in origins.zipIdx do
    if !(enabled[r]?).getD true then continue
    let (base,rows) ← v.mappedDynamic src layers origin
    let (_,pool) ← v.mappedPool src layers rows
    let i ← replacementRow rows ⟨pool⟩ needed text
    let some (k,old) := rows[i]? | throw "missing runtime path row"
    let row := base+i*f.dynamic.size
    if linkedTag.isSome || linked.isNone then
      let t := f.dynamic.locate .tag row
      tags := (← v.runtimeOrigin (some layers) src t.pos t.len,k)::tags
    else need (k == tag) "runtime path mode differs"
    let cell := f.dynamic.locate .value row
    let field ← v.runtimeOrigin (some layers) src cell.pos cell.len
    sites := sites.push ⟨field,⟨pool⟩,old,none⟩
  let allowed := fun s => v.dynamicFieldAllowed dyn origins
    (linked.any (·.field == s) || linkedTag == some s) s
  for (field,oldTag) in tags do
    if oldTag != tag then need (allowed field) "path mode overlaps retained data"
  let fixed := tags.map fun (s,_) => (s,StoredNeeded.encode f s.len tag)
  let some first := sites[0]? | return none
  let some (out,linkedIndex) ← assignPathIndices f src text sites first.field first.old
    (fun site => allowed site.field) fixed frame goals | return none
  retainRuntimeRelocations src out
  return some (out,linkedIndex)

def View.mipsGotSpan (v : View) (src : ByteArray) (layers : List LoadPages) (rows : Array (Nat × Nat))
    (count : Nat) : Except String Span := do
  let localCount ← versionDefinitionTagValue rows 0x7000000a
  let firstGlobal ← versionDefinitionTagValue rows 0x70000013
  need (firstGlobal ≤ count) "invalid MIPS global GOT range"
  v.runtimeOrigin (some layers) src (← versionDefinitionTagValue rows 3) ((localCount+count-firstGlobal)*v.format.word)

/-- A stationary MIPS edit keeps the numeric owners of version names. Elect the
    linked names and each loaded chain independently, including auxiliary names. -/
def mipsFitReads (v : View) (src : ByteArray) (dyn pool : Section) (slot : Span)
    (extentFields : List Span := []) : Except String (List Span) := do
  let f := v.format
  let rows ← f.rows src dyn.file
  need (!rows.any (fun row => row.1 == 0x6ffffef5 || verdefTag row.1) &&
    !v.sections.any (fun sec => sec.kind == 0x6ffffff6 || sec.kind == 0x6ffffffd))
    "MIPS fitting requires SysV hash and version requirements only"
  let sym ← v.section src ".dynsym"
  let hash ← v.section src ".hash"
  let count := sym.file.len / f.symbol.size
  need (dyn.kind == 6 && pool.kind == 3 && sym.kind == 11 && sym.link == dyn.link && hash.kind == 5 && v.sections[hash.link]? == some sym &&
    hash.file.len == 4*(2+f.read src hash.file.pos 4+count) &&
    (← versionDefinitionTagValue rows 11) == f.symbol.size &&
    f.read src (hash.file.pos+4) 4 == count && (← versionDefinitionTagValue rows 0x70000011) == count)
    "MIPS symbol owners differ"
  let objects ← objectLocations v src
  let mut reads := objects.filterMap (·.file) ++
    (← PathVersionNeeds.sectionsWith MappedPathSet.versionNameSpans src v).flatten.flatten
  for (_,layers,origins) in ← phtWorlds v (fun i => f.field src f.program (v.phBase i)) .both do
    reads := (← mappedObjectReads layers src.size (objects.map (·.memory)) (slot::extentFields)) ++ reads
    for origin in origins do
      let (base,rr) ← v.mappedDynamic src layers origin
      let (addr,strings) ← v.mappedPool src layers rr
      need (rr == rows && (← v.runtimeOrigin (some layers) src base dyn.file.len) == dyn.file &&
        (← v.runtimeOrigin (some layers) src addr strings.size) == pool.file &&
        (← v.runtimeOrigin (some layers) src (← versionDefinitionTagValue rr 6) sym.file.len) == sym.file &&
        (← v.runtimeOrigin (some layers) src (← versionDefinitionTagValue rr 4) hash.file.len) == hash.file)
        "MIPS runtime owners differ"
      let got ← v.mipsGotSpan src layers rr count
      if extentFields.isEmpty then reads := ⟨origin,v.pht.len⟩ :: reads
      else
        let extended : Span := ⟨dyn.file.pos,dyn.file.len+f.dynamic.size⟩
        need (origin == v.pht.pos && (← v.runtimeOrigin (some layers) src base extended.len) == extended)
          "independent extended DYNAMIC backing"
      reads := got :: reads
      for (addr,len,sites) in ← v.observeRelocationRows src (some layers) rr
          (fun _ a t operands => (a,t.records.size,operands)) do
        if len > 0 then reads := (← v.runtimeOrigin (some layers) src addr len) :: reads
        reads := (sites.flatten.toList.filterMap id).map (fun off => ⟨off,1⟩) ++ reads
      reads ← MappedPathSet.versionRoleReads v src layers rr strings count reads
  return reads

/-- The fitting replacement profile checks every physical DYNAMIC string owner
    and every linked symbol name. Unknown linked users
    require the allocating writer or another interpretation of their references. -/
def replaceSlot (input : ByteArray) (text : ByteArray) (force : Bool) (page : Nat := 4096)
    (needed : Option ByteArray := none) (versionedMips : Bool := false) : Except String ByteArray := do
  let v ← view input
  let f := v.format
  let dyn ← v.section input ".dynamic"
  let pool ← v.section input ".dynstr"
  let ds ← uniqueIndex v.sections (· == pool) "string pool"
  let dy ← uniqueIndex v.sections (· == dyn) "DYNAMIC"
  let physical := f.dynamic
  let count := dyn.file.len / physical.size
  let row := fun i => f.field input physical (dyn.file.pos+i*physical.size)
  let active ← f.rows input dyn.file
  let strings := pool.file.bytes input
  let i ← replacementRow active ⟨strings⟩ needed text
  let oldTag := row i .tag
  let tag := if needed.isSome then 1 else if force then 15 else 29
  let start := row i .value
  let some old := (StringTable.mk strings).lookup start | throw "invalid original path"
  if let some name := needed then
    need ((old == name || old == text) && !f.wide && !f.msb && f.field input f.header 0 .machine == 3)
      "fitted dependency replacement requires its source i386 name"
  if old == text && oldTag == tag then
    if needed.isSome then
      if (agreeI386Strings input).isOk then return input
    else if (checkSetStringRoles input input text tag []).isOk then return input
  need (oldTag == tag || (v.i386Pages input).isSome) "path-tag conversion requires the dynamic table writer"
  need (!(v.section input ".note.nixos.ldcache").isOk) "cache invalidation required"
  need (dyn.link == ds && ds != v.names && (← v.backing input pool.addr pool.file.len) == pool.file)
    "string pool ownership differs"
  let refs ← v.dynamicStrings input
  let roles ← v.stringRoles input
  let roleEffect := fun (visible : ByteArray) => roles.map fun rows =>
    match needed with
    | some name => replacedStrings rows 1 (some name) visible
    | none => setPathRefs tag (some visible) rows
  if (v.i386Pages input).isNone then
    need (roles.all (· == refs)) "source dynamic meanings differ"
  let machine := f.field input f.header 0 .machine
  let mips := versionedMips && force && needed.isNone && oldTag == tag && !f.wide && machine == 8 &&
    (input[7]? == some 0 || input[7]? == some 3) && active.any (·.1 == 0x6ffffffe)
  let alternatives := !f.wide && !f.msb && machine == 3
  let clearance := fun (previous valid : Bool) (reason : String) => do
    need (alternatives || valid) reason
    return previous && valid
  let mut writable ← clearance true (start > 0 && text.size ≤ old.size) "path replacement requires allocation"
  let stop := start+old.size
  let lo := occurrenceStart strings start
  let hits := fun n => lo ≤ n && n ≤ stop
  let defs ← if v.sections.any (·.kind == 0x6ffffffd) then do
    let observed ← v.versionDefinitions input
    writable ← clearance writable (!observed.names.any fun (off,_) => hits off) "shared version-definition name"
    pure (some observed)
  else pure none
  for (code,value) in active do
    if code == 6 then
      let ix ← uniqueIndex v.sections (fun s => s.kind == 11) "dynamic symbol table"
      let some syms := v.sections[ix]? | throw "symbol section index"
      need (syms.link == ds && syms.addr == value && (← v.backing input value syms.file.len) == syms.file)
        "runtime symbol owner differs"
    need ((code != 0x6ffffffe || mips) && (!verdefTag code || defs.isSome)) "version-table observers require allocating writer"
  let mut sharedString := false
  for j in [:count] do
    if j != i then
      let code := row j .tag
      if code == 1 || code == 14 || code == 15 || code == 29 then
        let shared := hits (row j .value)
        sharedString := sharedString || (!alternatives && shared)
        writable := writable && !shared
      else if !mips || j < active.size then
        need (knownPathConsumerFor machine (DynTag.decodeU64 code.toUInt64) ||
          (verdefTag code && defs.isSome && j < active.size) ||
          (mips && [0x70000001,0x70000005,0x70000006,0x7000000a,0x70000011,0x70000012,
            0x70000013,0x70000016,0x70000035].contains code)) "unknown dynamic consumer"
  for j in [:v.sections.size] do
    let some s := v.sections[j]? | throw "section index"
    if s.link == ds && j != dy then
      if defs.any (·.index == j) || (mips && s.kind == 0x6ffffffe) then continue
      need (s.kind == 2 || s.kind == 11) "uninterpreted linked string consumer"
      let schema := f.symbol
      need (s.file.len % schema.size == 0) "partial symbol table"
      for k in [:s.file.len/schema.size] do
        writable ← clearance writable (!hits (f.field input schema (s.file.pos+k*schema.size) .name)) "shared symbol name"
  let window : Span := ⟨pool.file.pos+start,old.size+1⟩
  writable ← clearance writable (!window.overlaps v.ehdr && !window.overlaps v.sht &&
    !window.overlaps v.pht && v.exclusive window (some pool)) "path overlaps retained data"
  let ordinary ← if mips then do
    need (writable && !sharedString) "shared MIPS path slot"
    let reads ← mipsFitReads v input dyn pool window
    let patch := rewritePathRange (window.bytes input) 0 old.size text
    DynamicRows.write input [(window,patch)] (reads.filter (·.overlaps window))
  else pure (if writable then rewritePathRange input window.pos (window.pos+old.size) text else input)
  let (out,pos) ← if sharedString then do
    -- A live physical row still names the old pool bytes. Keep its index and
    -- bytes while the search-path row names the new spelling at the pool end.
    let .ok out := (do
      let out ← insertDynamicString input text tag false none page true true none true
      retainedPathStorage v (← view out) input out
      pure out) | throw "shared dynamic string"
    pure (out,pool.file.pos+strings.size)
  else if alternatives then do
    -- The write support is the old path window. Compare the planned bytes
    -- only where an elected source addend actually reads that window.
    let (_,tables) ← observeRelocationSites input fun _ _ _ sites => sites
    let sites := tables.flatten
    let kept := sites.all fun site => site.read input == site.read ordinary
    let frame := (sites.flatten.filterMap id).toList.map fun off => (⟨off,1⟩ : Span)
    let layers := (v.i386Pages input).getD []
    let origins ← if layers.isEmpty then pure [] else v.i386ProgramOrigins input layers
    let ordinaryOk ← if oldTag == tag && writable && kept then do
      let visible ← requestedCString ordinary window.pos text
      pure ((v.stringRoles ordinary).toOption == some (roleEffect visible))
    else pure false
    if ordinaryOk && (needed.isSome || roles.all (· == refs)) then pure (ordinary,window.pos) else
      -- A path occurrence can itself be a loader's implicit addend. A stored
      -- spelling, including a suffix, realizes the request by changing only
      -- the selected DYNAMIC index and leaving the live old bytes intact.
      let base := dyn.file.pos+i*physical.size
      let word := physical.locate .value base
      let tagField := if layers.isEmpty || needed.isSome then none else some (physical.locate .tag base)
      let assign := fun source => storedPathIndices v source text tag dyn
        (some ⟨word,⟨pool.file.bytes source⟩,start,none⟩) layers origins needed tagField frame
      let some (out,off) ← assign input | do
        need writable "no compatible stored index and path bytes are shared or too short"
        if ordinaryOk then pure (ordinary,window.pos)
        else if kept && !origins.isEmpty then
          let alt ← mirrorPath v input ordinary text strings active window start layers origins needed
          if oldTag == tag then pure (alt,window.pos) else
            let some (converted,off) ← assign alt | throw "rewritten path has no compatible index"
            retainRuntimeRelocations input converted
            pure (converted,pool.file.pos+off)
        else
          need (oldTag == tag) "mode conversion needs a writable or stored spelling"
          -- The fitted copy keeps the original aliased allocation live.
          let alt ← insertDynamicString input text tag false none page true true (some start)
          let checked ← view alt
          retainedPathStorage v checked input alt
          retainRuntimeRelocations input alt
          if let some before := defs then
            need (before.retained (← checked.versionDefinitions alt)) "version-definition readback differs"
          return alt
      pure (out,pool.file.pos+off)
    else do
      need writable "path bytes are shared or too short"
      pure (ordinary,window.pos)
  let target ← view out
  let value ← requestedCString out pos text
  need ((← target.stringRoles out) == roleEffect value)
    "replacement readback differs"
  if let some source := defs then
    need (source.retained (← target.versionDefinitions out)) "version-definition readback differs"
  return out

namespace StoredRunpath

structure Plan where
  site : PathIndex
  fixed : StoredNeeded.Words
  symbol : Span
  strings : Span
  retained : List Span

def Plan.frame (p : Plan) := p.symbol :: p.strings :: p.retained

def Header.prefixSpans (h : Header) (count : Nat) :=
  (List.range count).flatMap fun i => [h.field i .tag,h.field i .value]

def makePlan (src : ByteArray) (r : Read) (ss : List Span) : Plan :=
  let h := r.head
  let n := r.rows.length
  let tag := h.field n .tag
  let reads := ss ++ h.prefixSpans n ++ [h.field (n+1) .tag] ++
    (h.v.sections.toList.filterMap fun s => if s != h.dyn && s.kind != 8 then some s.file else none) ++
    (h.v.segments.toList.filterMap fun p => if [1,2,0x6474e552].contains p.kind then none else some p.file)
  ⟨⟨h.field n .value,⟨(h.commonPool r.rows).bytes src⟩,0,none⟩,[(tag,StoredNeeded.encode h.v.format tag.len 29)],r.sym.file,h.commonPool r.rows,reads⟩

def prepare (v : View) (src text : ByteArray) : Except String Plan := do
  let (r,ss) ← read src
  let h := r.head
  let n := r.rows.length
  need (v.format == h.v.format && !text.isEmpty && !text.data.contains 0 &&
    !r.rows.any (fun (t,_) => t == 15 || t == 29)) "expected an absent path"
  let _ ← refStrings ((h.commonPool r.rows).bytes src) r.rows.toArray
  need (n+1 < h.capacity && (h.row src (n+1)).1 == 0)
    "missing following DYNAMIC terminator"
  return makePlan src r ss

def samePath (src text : ByteArray) : Bool :=
  (observe src).toOption.any fun (refs,_) => refs.filter (fun r => pathTag r.1) == #[(29,text)]

def set (v : View) (src text : ByteArray) : Except String ByteArray := do
  let p ← prepare v src text
  let some (out,_) ← assignPathIndices v.format src text #[p.site] p.site.field p.site.old
    (fun _ => true) p.fixed p.frame | throw "requested path absent from the stored pool"
  return out

/-- Existing storage first; extend only the linked declaration when the original
runtime table already contains the required live record and following NULL. -/
def setWithCapacity (v : View) (src text : ByteArray) : Except String ByteArray :=
  match set v src text with
  | .ok out => .ok out
  | .error _ => do
    let middle ← capacitySource src
    set (← view middle) middle text

end StoredRunpath

def activeDebug (rows : Array (Nat × Nat)) := rows.any (·.1 == 21)

def View.debugTables (v : View) (src : ByteArray) (dyn : Section) :=
  v.worldValues src .both fun _ layers origins => origins.mapM fun origin => do
    let extents := v.dynamicExtents src origin
    let (_,rows) ← v.readDynamicExtent src (some layers) extents "expected one runtime DYNAMIC"
    return (activeDebug rows, extents == #[⟨dyn.addr,dyn.file.len⟩])

/-- Reuse one adjacent unowned NULL under the same declared and mapped LOAD.
    Change only the three size fields of the elected section and segment. -/
def View.debugRoom (v : View) (src : ByteArray) (dyn pool : Section) :
    Except String (Span × StoredNeeded.Words × List Span) := do
  let f := v.format
  let si ← uniqueIndex v.sections (· == dyn) "ambiguous DYNAMIC section"
  let pi ← uniqueIndex v.segments (·.kind == 2) "ambiguous DYNAMIC program"
  let ph := v.phBase pi
  let pv := f.field src f.program ph
  let stride := f.dynamic.size
  let extra : Span := ⟨dyn.file.pos+dyn.file.len,stride⟩
  let n := dyn.file.len+stride
  let wide : Span := ⟨dyn.file.pos,n⟩
  need (pv .offset == dyn.file.pos && pv .address == dyn.addr && pv .fileSize == dyn.file.len &&
    pv .memorySize == dyn.file.len && wide.within src.size && extra.bytes src == ⟨Array.replicate stride 0⟩ &&
    !(v.ehdr.overlaps v.pht || v.pht.overlaps v.sht || v.sht.overlaps v.ehdr) &&
    ![v.ehdr,v.pht,v.sht].any (wide.overlaps ·) &&
    !v.sections.any (fun s => s.kind != 8 && extra.overlaps s.file) &&
    !v.segments.any (fun p => p.kind != 1 && extra.overlaps p.file)) "no owned adjacent NULL"
  need (v.segments.zipIdx.any fun (seg,j) =>
    let load := f.field src f.program (v.phBase j)
    seg.kind == 1 && seg.file.pos ≤ wide.pos && wide.pos+n ≤ seg.file.pos+seg.file.len &&
      load .address + (wide.pos-seg.file.pos) == dyn.addr &&
      dyn.addr+n ≤ load .address+load .memorySize) "no declared LOAD backing for adjacent record"
  let cells := [f.program.locate .fileSize ph,f.program.locate .memorySize ph,
    f.sectionTable.locate .fileSize (v.shBase si)]
  need (cells.all fun s => s.len == f.word && s.within src.size && n < 256^s.len)
    "unrepresentable DYNAMIC extent"
  let words := cells.map fun s => (s,StoredNeeded.encode f s.len n)
  let reads ← mipsFitReads v src dyn pool dyn.file cells
  let payloads := [v.ehdr] ++ (v.sections.toList.filter (fun s => s != dyn && s.kind != 8)).map (·.file) ++
    (v.segments.toList.filter (fun p => p.kind != 1 && p.kind != 2 && !(p.kind == 6 && p.file == v.pht))).map (·.file)
  return (wide,words,reads ++ payloads)

/-- Keep an active debugger entry. Otherwise prepend a zero entry in the
    shared table, retaining the address denoted by each slot-relative word. -/
def addMipsDebugTag (src : ByteArray) : Except String ByteArray := do
  let v ← view src
  let dyn ← v.section src ".dynamic"
  let rows ← v.format.rows src dyn.file
  let worlds ← v.debugTables src dyn
  if activeDebug rows && worlds.all (fun (_,roles) => roles.all Prod.fst) then return src
  need (!activeDebug rows && worlds.all (fun (_,roles) => roles.all (fun (seen,shared) => !seen && shared)))
    "debug insertion requires a common DYNAMIC table"
  let pool ← v.section src ".dynstr"
  let (table,headers,reads) ← if dyn.file.len == (rows.size+1)*v.format.dynamic.size then
    v.debugRoom src dyn pool
  else do
    let fixed ← mipsFitReads v src dyn pool dyn.file
    pure (dyn.file,[],fixed ++ v.compactionReads dyn)
  let words ← v.format.placeRow src table rows none 21 0 headers
  DynamicRows.write src words reads

/-- Physical rows after the active terminator retain their words and known
string references, independently of active loader path selection. -/
def mipsPathResidual (v : View) (src : ByteArray) (dyn pool : Section) := (do
  let f := v.format
  let active ← f.rows src dyn.file
  let tail := ((Array.range (dyn.file.len/f.dynamic.size)).drop (active.size+1)).map fun i =>
    let row := f.field src f.dynamic (dyn.file.pos+i*f.dynamic.size)
    (row .tag,row .value)
  return (tail,← refStrings (pool.file.bytes src) tail) : Except String _)

def mipsGrowthNameTag (tag : Nat) := tag == 0x6ffffefc || tag == 0x7ffffffd

/-- Original spelling and the byte ranges elected by its other consumers. -/
def mipsGrowthProtection (v : View) (src : ByteArray) : Except String (Span × List Span) := do
  let f := v.format
  let dyn ← v.section src ".dynamic"
  let pool ← v.section src ".dynstr"
  let syms ← v.section src ".dynsym"
  let rows ← f.rows src dyn.file
  let poolIndex ← uniqueIndex v.sections (· == pool) "MIPS path pool"
  let some (_,index) := rows.find? (fun (k,_) => pathTag k) | throw "missing MIPS path"
  let some old := (StringTable.mk (pool.file.bytes src)).lookup index | throw "invalid MIPS path"
  need (index > 0 && !old.isEmpty && syms.link == poolIndex && dyn.link == poolIndex &&
    rows.all (fun (k,_) => knownPathConsumer (DynTag.decodeU64 k.toUInt64) || mipsGrowthNameTag k ||
      [0x70000001,0x70000005,0x70000006,0x7000000a,0x70000011,0x70000012,0x70000013,
       0x70000016,0x70000035].contains k) && !rows.any (fun (k,_) => verdefTag k) &&
    v.sections.all (fun s => s.link != poolIndex || [2,6,11,0x6ffffffe].contains s.kind))
    "uninterpreted MIPS path consumer"
  let mut names := (← refStrings (pool.file.bytes src) rows).toList.filterMap fun (k,n) =>
    if pathTag k then none else some n
  names := ((← mipsPathResidual v src dyn pool).2.map Prod.snd).toList ++ names
  for s in v.sections.filter (fun s => s.link == poolIndex && (s.kind == 2 || s.kind == 11)) do
    names := (← StoredRunpath.names f (s.file.bytes src) (pool.file.bytes src)).toList.filterMap id ++ names
  let mut reads ← mipsFitReads v src dyn pool ⟨pool.file.pos+index,old.size⟩
  for (k,i) in rows do
    if mipsGrowthNameTag k then
      let some n := (StringTable.mk (pool.file.bytes src)).lookup i | throw "invalid retained dynamic string"
      reads := MappedPathSet.versionNameSpan pool.file i n :: reads
  for r in MappedPathSet.spellingReads (pool.file.bytes src) names do
    reads := ⟨pool.file.pos+r.pos,r.len⟩ :: reads
  let area : Span := ⟨pool.file.pos+index,old.size⟩
  need (!area.overlaps v.ehdr && !area.overlaps v.pht && !area.overlaps v.sht && v.exclusive area (some pool))
    "MIPS path overlaps protected storage"
  return (area,reads)

def mipsPathSource (v : View) (src : ByteArray) (keep : Bool) : Except String ByteArray := do
  let (area,reads) ← mipsGrowthProtection v src
  if keep then return src
  let mut out := src
  for i in [area.pos:area.pos+area.len] do
    unless reads.any (·.overlaps ⟨i,1⟩) do out := out.set! i 0
  return out

def mipsPathObjects (src : ByteArray) : Except String (List (Nat × List ObjectValue)) := do
  let v ← view src
  let os ← objectLocations v src
  v.worldValues src .both fun _ layers _ => objectValues v src layers os

/-- The version and mapped-name observations share the same elected role and pool. -/
def mipsVersionRead (src : ByteArray) (strings : List MappedRequirements.Role → Except String α)
    (tail : View → ByteArray → Section → Section → Except String β) := (do
  let v ← view src
  let linked ← PathVersionNeeds.sections src v
  let values ← v.worldValues src .both fun _ layers origins => do
    let roles ← origins.mapM (MappedRequirements.readRole v src layers)
    return (← strings roles, MappedRequirements.rolesMeaning v.format roles [])
  return (linked,values,← tail v src (← v.section src ".dynamic") (← v.section src ".dynstr")) : Except String _)

def mipsPathVersions (src : ByteArray) := mipsVersionRead src
  (fun rs => pure (rs.map fun r => r.strings.filter fun (tag,_) => !pathTag tag)) mipsPathResidual

/-- Ordered active path and library names for the growing setter. Preserve the
    other version and post-terminator observations on the same reads. -/
def mipsGrowthVersions (src : ByteArray) (request : Option (Nat × ByteArray)) := Id.run do
  let names := fun pool rows => do
    let values ← pathRoleStrings pool rows
    return match request with
      | none => values
      | some (tag,text) => values.map fun (k,n) => if pathTag k then (tag,some text) else (k,n)
  return mipsVersionRead src (fun rs => rs.mapM fun r => names r.pool.2 r.dynamic.2) fun v bs dyn pool => do
    let linked ← names (pool.file.bytes bs) (← v.format.rows bs dyn.file)
    return (linked,← mipsPathResidual v bs dyn pool)

/-- Change only the single active tag in each elected table. Each table's
    pool, indices, other rows and residual bytes remain original reads. -/
def mipsModePlan (v : View) (src text : ByteArray) (tag : Nat) := do
  let dyn ← v.section src ".dynamic"
  let some pool := v.sections[dyn.link]? | throw "missing linked path pool"
  let (roles,frame) ← v.mipsTables src dyn pool fun layers rows extent => do
    let got ← v.mipsGotSpan src layers rows (← versionDefinitionTagValue rows 0x70000011)
    return (extent,[got])
  let mut words : StoredNeeded.Words := []
  let mut reads := frame
  for r in roles do
    let i ← stringRow r.rows ⟨r.pool.bytes src⟩ none
    let (k,index) := r.rows[i]!
    need ((StringTable.mk (r.pool.bytes src)).lookup index == some text) "different original path spelling"
    let field := v.format.dynamic.locate .tag (r.table.pos+i*v.format.dynamic.size)
    if k != tag then words := (field,StoredNeeded.encode v.format field.len tag) :: words
    else reads := field :: reads
    reads := r.pool :: outsideFields r.table [field] ++ reads
  return (words.eraseDups, reads.eraseDups)

def mipsPathMode (v : View) (src text : ByteArray) (tag : Nat) : Except String ByteArray := do
  let (words,reads) ← mipsModePlan v src text tag
  let out ← DynamicRows.write src words reads
  retainMipsRoles src out (some (setPathRefs tag none))
  need ((← mipsPathVersions src) == (← mipsPathVersions out) && (← mipsPathObjects src) == (← mipsPathObjects out))
    "MIPS path mode changes a version or object"
  retainRuntimeRelocations src out
  return out

def setClassPath (input : ByteArray) (text : ByteArray) (force : Bool)
    (interp : Option ByteArray) (page : Nat) (keepOld : Bool) : Except String ByteArray := do
  let v ← view input
  if !force && interp.isNone then
    if let .ok target := StoredRunpath.setWithCapacity v input text then return target
    if StoredRunpath.samePath input text then return input
  let refs ← v.dynamicStrings input
  if refs.any (fun (t,_) => t == 15 || t == 29) then
    let source ← match interp with
      | some ip => if ip.isEmpty then pure input else v.setInterpreter input ip
      | none => pure input
    let tag := if force then 15 else 29
    if linuxMips32 input && interp.isNone && refs.any (fun (k,n) => pathTag k && n == text) then
      if let .ok out := mipsPathMode v input text tag then return out
    match replaceSlot source text force page (versionedMips := interp.isNone && !keepOld) with
    | .ok out => return out
    | .error why =>
      let previous := do
        unless appendedPath refs tag text do throw why
        let out ← insertDynamicString source text tag false none page keepOld true
        retainedPathStorage (← view source) (← view out) source out
        return out
      match previous with
      | .ok out => return out
      | .error previousError =>
        unless linuxMips32 source && interp.isNone && !keepOld && !text.isEmpty do throw previousError
        let versions ← mipsGrowthVersions source (some (tag,InterpSection.visible text))
        let cleaned ← mipsPathSource (← view source) source false
        let out ← insertDynamicString cleaned text tag false none page false true (mipsPath := true)
        retainMipsRoles source out (some (setPathRefs tag (some (InterpSection.visible text))))
        need ((← mipsPathObjects source) == (← mipsPathObjects out)) "MIPS initial object value changed"
        need (versions == (← mipsGrowthVersions out none)) "MIPS version, symbol or dynamic name changed"
        retainRuntimeRelocations source out
        return out
  else insertPath input text force interp page keepOld

/-- Source election and finite original byte equations suffice for the public dispatcher
and for the ordered symbol names decoded at the elected extents. -/
theorem setClassPath_stored (source : view src = .ok v) (layout : StoredRunpath.prepare v src text = .ok p)
    (resources : PathIndex.Resources v.format src text #[p.site] (fun _ => true) picked p.fixed p.frame) :
    let out := StoredNeeded.emit src (PathIndex.words v.format picked ++ p.fixed)
    setClassPath src text false none page keepOld = .ok out ∧
      StoredRunpath.names v.format (p.symbol.bytes out) (p.strings.bytes out) =
      StoredRunpath.names v.format (p.symbol.bytes src) (p.strings.bytes src) := by
  have assigned := assignPathIndices_useful (linked := p.site.field) (initial := p.site.old) resources
  have sym := assignPathIndices_frame resources (span := p.symbol) (by simp [StoredRunpath.Plan.frame])
  have pool := assignPathIndices_frame resources (span := p.strings) (by simp [StoredRunpath.Plan.frame])
  constructor
  · simp [setClassPath, source, StoredRunpath.setWithCapacity, StoredRunpath.set, layout, assigned, Bind.bind, Except.bind, Pure.pure, Except.pure]
  · rw [sym,pool]


namespace StoredRunpath

/-- The retained prefix, one new row, and the next source NULL establish the
entire fresh scan. The writer only needs original observations and capacity. -/
theorem appended_prefix (r : Read) (ss : List Span)
    (sourceRows : r.head.rows src = .ok r.rows)
    (room : r.rows.length+1 < r.head.capacity)
    (following : (r.head.row src (r.rows.length+1)).1 = 0)
    (tagFit : 29 < 256^(r.head.field r.rows.length .tag).len)
    (indexFit : index < 256^(r.head.field r.rows.length .value).len) :
    let p := makePlan src r ss
    let ws := PathIndex.words r.head.v.format [(p.site,index)] ++ p.fixed
    Prefix src ws p.frame r.head (r.rows ++ [(29,index)]) := by
  let h := r.head
  let rs := r.rows
  let p := makePlan src r ss
  let ws := PathIndex.words h.v.format [(p.site,index)] ++ p.fixed
  have orig := active_source sourceRows
  have tagMem (j : Nat) (hj : j < r.rows.length) : h.field j .tag ∈ p.frame := by
    simp [p,makePlan,Plan.frame,h,Header.prefixSpans]
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j,hj,Or.inl rfl⟩)))
  have valMem (j : Nat) (hj : j < r.rows.length) : h.field j .value ∈ p.frame := by
    simp [p,makePlan,Plan.frame,h,Header.prefixSpans]
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j,hj,Or.inr rfl⟩)))
  have retained (j : Fin rs.length) :
      Cell src h.v.format ws p.frame (h.field j .tag) rs[j].1 ∧
      Cell src h.v.format ws p.frame (h.field j .value) rs[j].2 := by
    have atj : h.row src j = rs[j] := by simpa [rs,h] using orig.2 j
    exact ⟨.retained (tagMem _ j.isLt) (congrArg Prod.fst atj),.retained (valMem _ j.isLt) (congrArg Prod.snd atj)⟩
  have lastTag : Cell src h.v.format ws p.frame (h.field rs.length .tag) 29 :=
    .written (by simp [ws,p,makePlan,PathIndex.words,h,rs]) tagFit
  have lastValue : Cell src h.v.format ws p.frame (h.field rs.length .value) index :=
    .written (by simp [ws,p,makePlan,PathIndex.words,h,rs]) indexFit
  refine ⟨by simpa using room,?_,?_,?_,?_⟩
  · intro x hx
    simp only [List.mem_append,List.mem_singleton] at hx
    rcases hx with a|rfl
    · exact orig.1 x a
    · exact (by decide : (29 : Nat) ≠ 0)
  · intro j
    by_cases lt : j.val < rs.length
    · simpa [rs,List.getElem_append_left lt] using (retained ⟨j.val,lt⟩).1
    · have eq : j.val = rs.length := by have := j.isLt; simp [rs] at *; omega
      simpa [rs,eq,List.getElem_append_right (Nat.le_of_not_lt lt)] using lastTag
  · intro j
    by_cases lt : j.val < rs.length
    · simpa [rs,List.getElem_append_left lt] using (retained ⟨j.val,lt⟩).2
    · have eq : j.val = rs.length := by have := j.isLt; simp [rs] at *; omega
      simpa [rs,eq,List.getElem_append_right (Nat.le_of_not_lt lt)] using lastValue
  · simp only [List.length_append,List.length_singleton]
    exact .retained (by simp [makePlan,Plan.frame]) following


/-- Independent, finite source facts for the stored request. All byte readers
in this record use the original file. -/
structure Source (v : View) (src text : ByteArray) (r : Read) (ss : List Span) (i : Nat) : Prop where
  viewSource : view src = .ok v
  format : v.format = r.head.v.format
  headerSource : (header src.size).run src = .ok (r.head,ss)
  rowsSource : r.head.rows src = .ok r.rows
  symbolSource : r.head.symbol src.size r.rows = .ok r.sym
  namesSource : names r.head.v.format (r.sym.file.bytes src) ((r.head.commonPool r.rows).bytes src) = .ok r.names
  preparation : prepare v src text = .ok (makePlan src r ss)
  room : r.rows.length+1 < r.head.capacity
  following : (r.head.row src (r.rows.length+1)).1 = 0
  tagBound : 29 < 256^(r.head.field r.rows.length .tag).len
  indexBound : i < 256^(r.head.field r.rows.length .value).len
  denotes : (StringTable.mk ((r.head.commonPool r.rows).bytes src)).lookup i = some text
  allocation : let p := makePlan src r ss
               PathIndex.Resources v.format src text #[p.site] (fun _ => true) [(p.site,i)] p.fixed p.frame

theorem set_fresh (source : Source v src text r ss i) :
    ∃ out, setClassPath src text false none page keepOld = .ok out ∧
      read out = .ok (⟨r.head,r.rows ++ [(29,i)],r.sym,r.names⟩,ss) ∧
      (StringTable.mk ((r.head.commonPool r.rows).bytes out)).lookup i = some text := by
  let p := makePlan src r ss
  let ws := PathIndex.words v.format [(p.site,i)] ++ p.fixed
  have assigned := source.allocation
  have licence : StoredNeeded.Licensed src ws p.frame := assigned.2
  refine ⟨StoredNeeded.emit src ws,(setClassPath_stored source.viewSource source.preparation assigned).1,?_,?_⟩
  · apply read_emit source.headerSource _ licence
    · rw [show ws = PathIndex.words r.head.v.format [(p.site,i)] ++ p.fixed by simp [ws,source.format]]
      exact appended_prefix r ss source.rowsSource source.room source.following source.tagBound source.indexBound
    · simpa [Header.symbol_append] using source.symbolSource
    · simp [p,makePlan,Plan.frame]
    · simp [p,makePlan,Plan.frame,Header.commonPool_append]
    · simpa only [Header.commonPool_append] using source.namesSource
    · intro s member
      simp [p,makePlan,Plan.frame,member]
  · rw [StoredNeeded.emit_read licence (by simp [p,makePlan,Plan.frame] : r.head.commonPool r.rows ∈ p.frame)]
    exact source.denotes

end StoredRunpath

/-- Realize per-role search texts through independently selected source indices. -/
def assignRolePaths (v : View) (input : ByteArray) (goals : List (Option ByteArray))
    (force : Bool) (layers : List LoadPages) : Except String ByteArray := do
  let dyn ← v.section input ".dynamic"
  let pool ← v.section input ".dynstr"
  let strings := pool.file.bytes input
  let origins ← v.i386ProgramRoles input layers
  need (goals.length == origins.length+1) "missing role request"
  let goal :: mapped := goals | throw "missing section role"
  let (linked,tagField) ← if goal.isSome then do
    let i ← stringRow (← v.format.rows input dyn.file) ⟨strings⟩ none
    let base := dyn.file.pos+i*v.format.dynamic.size
    let field := v.format.dynamic.locate .value base
    pure (some (⟨field,⟨strings⟩,v.format.read input field.pos field.len,none⟩ : PathIndex),
      some (v.format.dynamic.locate .tag base))
  else pure (none,none)
  let (_,roles) ← observeRelocationSites input fun _ _ _ sites => sites
  let frame := (roles.flatten.flatten.filterMap id).toList.map fun offset => (⟨offset,1⟩ : Span)
  let some (out,_) ← storedPathIndices v input {} (if force then 15 else 29) dyn linked layers origins
    none tagField frame (goals.filterMap id).toArray (mapped.map Option.isSome).toArray | throw "no compatible per-role path indices"
  return out

/-- Ordered file payloads of OS-specific program records. GNU_STACK
describes stack permissions and GNU_RELRO describes a protected memory range. -/
def osPathPayloads (src : ByteArray) : Except String (Array (Nat × ByteSlice)) := do
  let v ← view src
  let mut payloads := #[]
  for p in v.segments do
    if 0x60000000 ≤ p.kind && p.kind ≤ 0x6fffffff &&
        p.kind != 0x6474e551 && p.kind != 0x6474e552 then
      unless p.file.within src.size do throw "OS-specific program payload outside file"
      payloads := payloads.push (p.kind, src.toByteSlice p.file.pos (p.file.pos + p.file.len))
  return payloads

end Patchelf.Elf.ClassView
