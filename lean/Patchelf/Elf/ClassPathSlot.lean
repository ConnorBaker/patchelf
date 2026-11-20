module

public import Patchelf.Elf.StoredNeeded
public import Patchelf.Elf.Ops.ReplacePath

@[expose] public section
namespace Patchelf.Elf.ClassView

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
      need (get 0 > 0 && get 4 == 1 && (tag == 4 || get 8 > 0)) "unsupported empty hash table"
      let buckets := if tag == 4 then 8 else 16 + f.word * get 8
      let extent := buckets + 4*(get 0 + if tag == 4 then 1 else 0)
      let area ← keep val extent
      need ((area.extract buckets extent).data.all (· == 0)) "runtime hash selects a dynamic symbol"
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
    (window : Span) (index : Nat) (layers : List LoadPages) (origins : List Nat) : Except String ByteArray := do
  let mut out := ordinary
  for origin in origins do
    let (active,addr,strings) ← v.mappedStringTable source layers origin
    need (active == rows && strings == pool) "distinct runtime string ownership requires another placement"
    let va := addr+index
    let field ← v.runtimeOrigin (some layers) source va window.len
    if field == window then continue
    need (!field.overlaps window && !field.overlaps v.ehdr && !field.overlaps v.sht &&
      origins.all (fun p => !field.overlaps ⟨p,v.pht.len⟩) && v.exclusive field &&
      layers.all (fun l => !field.overlaps ⟨l.fileBase,l.fileVA.len⟩ ||
        l.fileVA.pos+field.pos == va+l.fileBase)) "runtime path overlaps retained data"
    out := rewritePathRange out field.pos (field.pos+field.len-1) text
  retainRuntimeRelocations source out
  return out

/-- The same physical DYNAMIC word may feed several pools. Distinct words
can independently choose different indices for the same requested spelling. -/
structure PathIndex where
  field : Span
  pool : StringTable
  old : Nat

def stringRow (rows : Array (Nat × Nat)) (pool : StringTable) (needed : Option ByteArray) :=
  match needed with
  | none => uniqueIndex rows (fun (k,_) => k == 15 || k == 29) "active search path"
  | some name => uniqueIndex rows (fun (k,ix) => k == 1 && pool.lookup ix == some name) "matching dependency"

def storedPathIndices (v : View) (src text : ByteArray) (tag : Nat) (dyn : Section)
    (linked : PathIndex) (layers : List LoadPages) (origins : List Nat) (needed : Option ByteArray := none) :
    Except String (Option (ByteArray × Nat)) := do
  let f := v.format
  let mut sites := #[linked]
  for origin in origins do
    let (base,rows) ← v.mappedDynamic src layers origin
    let (_,pool) ← v.mappedPool src layers rows
    let i ← stringRow rows ⟨pool⟩ needed
    let some (k,old) := rows[i]? | throw "missing runtime path row"
    need (k == tag) "runtime path mode differs"
    let cell := f.dynamic.locate .value (base+i*f.dynamic.size)
    let field ← v.runtimeOrigin (some layers) src cell.pos cell.len
    sites := sites.push ⟨field,⟨pool⟩,old⟩
  let mut words : StoredNeeded.Words := []
  let mut linkedIndex := linked.old
  for site in sites do
    let s := site.field
    let shared := sites.filter (·.field == s)
    let fits := fun i => shared.all fun r => (StoredNeeded.Site.mk false s r.pool r.pool).matchesWindows i (text,text)
    let idx ← if fits site.old then pure site.old else
      match (0...(min site.pool.bytes.size (256^s.len))).iter.find? fits with
      | some idx => pure idx
      | none => return none
    if s == linked.field then linkedIndex := idx
    if site.old != idx then
      need (!s.overlaps v.ehdr && !s.overlaps v.pht && !s.overlaps v.sht &&
        origins.all (fun p => !s.overlaps ⟨p,v.pht.len⟩) &&
        v.sections.all (fun sec => (s == linked.field && sec == dyn) || sec.kind == 8 || !s.overlaps sec.file) &&
        v.segments.all (fun p => p.kind == 1 || p.kind == 0x6474e552 || !s.overlaps p.file ||
          (s == linked.field && p.kind == 2 && p.file.pos == dyn.file.pos && s.pos+s.len ≤ p.file.pos+p.file.len)))
        "path index overlaps retained data"
    words := (s,StoredNeeded.encode f s.len idx)::words
  need (decide (StoredNeeded.Licensed src words [])) "incompatible shared path-index bytes"
  let out := StoredNeeded.emit src words
  retainRuntimeRelocations src out
  return some (out,linkedIndex)

/-- The fitting replacement profile checks every physical DYNAMIC string owner
    and every linked symbol name. Unknown linked users
    require the allocating writer or another interpretation of their references. -/
def replaceSlot (input : ByteArray) (text : ByteArray) (force : Bool) (page : Nat := 4096)
    (needed : Option ByteArray := none) : Except String ByteArray := do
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
  let i ← stringRow active ⟨strings⟩ needed
  let oldTag := row i .tag
  let tag := if needed.isSome then 1 else if force then 15 else 29
  let start := row i .value
  let some old := (StringTable.mk strings).lookup start | throw "invalid original path"
  if let some name := needed then
    need (old == name && !f.wide && !f.msb && f.field input f.header 0 .machine == 3)
      "fitted dependency replacement requires its source i386 name"
  if old == text && oldTag == tag && (agreeI386Strings input).isOk then return input
  need (oldTag == tag) "path-tag conversion requires the dynamic table writer"
  need (!(v.section input ".note.nixos.ldcache").isOk) "cache invalidation required"
  need (dyn.link == ds && ds != v.names && (← v.backing input pool.addr pool.file.len) == pool.file)
    "string pool ownership differs"
  let refs ← v.dynamicStrings input
  if (v.i386Pages input).isSome then agreeI386RetainedStrings input
  else need ((← runtimeStrings v input) == refs) "source dynamic meanings differ"
  let mut writable := start > 0 && text.size ≤ old.size
  let stop := start+old.size
  let lo := occurrenceStart strings start
  let hits := fun n => lo ≤ n && n ≤ stop
  let machine := f.field input f.header 0 .machine
  let defs ← if v.sections.any (·.kind == 0x6ffffffd) then do
    let observed ← v.versionDefinitions input
    writable := writable && !observed.names.any fun (off,_) => hits off
    pure (some observed)
  else pure none
  for (code,value) in active do
    if code == 6 then
      let ix ← uniqueIndex v.sections (fun s => s.kind == 11) "dynamic symbol table"
      let some syms := v.sections[ix]? | throw "symbol section index"
      need (syms.link == ds && syms.addr == value && (← v.backing input value syms.file.len) == syms.file)
        "runtime symbol owner differs"
    need (code != 0x6ffffffe && (!verdefTag code || defs.isSome)) "version-table observers require allocating writer"
  for j in [:count] do
    if j != i then
      let code := row j .tag
      if code == 1 || code == 14 || code == 15 || code == 29 then
        writable := writable && !hits (row j .value)
      else
        need (knownPathConsumerFor machine (DynTag.decodeU64 code.toUInt64) ||
          (verdefTag code && defs.isSome && j < active.size)) "unknown dynamic consumer"
  for j in [:v.sections.size] do
    let some s := v.sections[j]? | throw "section index"
    if s.link == ds && j != dy then
      if defs.any (·.index == j) then continue
      need (s.kind == 2 || s.kind == 11) "uninterpreted linked string consumer"
      let schema := f.symbol
      need (s.file.len % schema.size == 0) "partial symbol table"
      for k in [:s.file.len/schema.size] do
        writable := writable && !hits (f.field input schema (s.file.pos+k*schema.size) .name)
  let window : Span := ⟨pool.file.pos+start,old.size+1⟩
  writable := writable && !window.overlaps v.ehdr && !window.overlaps v.sht &&
    !window.overlaps v.pht && v.exclusive window (some pool)
  let ordinary := if writable then rewritePathRange input window.pos (window.pos+old.size) text else input
  let (out,pos) ← if !f.wide && !f.msb && machine == 3 then do
    -- The write support is the old path window. Compare the planned bytes
    -- only where an elected source addend actually reads that window.
    let (_,kept) ← observeRelocationSites input fun _ _ _ sites => sites.all fun site =>
      site.read input == site.read ordinary
    let layers := (v.i386Pages input).getD []
    let origins ← if layers.isEmpty then pure [] else v.i386ProgramOrigins input layers
    let ordinaryOk ← if writable && kept.all id then do
      let visible ← requestedCString ordinary window.pos text
      let expected := replacedStrings refs oldTag needed visible
      pure ((runtimeStrings v ordinary).toOption == some expected)
    else pure false
    if ordinaryOk && (runtimeStrings v input).toOption == some refs then pure (ordinary,window.pos) else
      -- A path occurrence can itself be a loader's implicit addend. A stored
      -- spelling, including a suffix, realizes the request by changing only
      -- the selected DYNAMIC index and leaving the live old bytes intact.
      let base := dyn.file.pos+i*physical.size
      let word := physical.locate .value base
      let some (out,off) ← storedPathIndices v input text tag dyn ⟨word,⟨strings⟩,start⟩ layers origins needed | do
        need writable "no compatible stored index and path bytes are shared or too short"
        if ordinaryOk then pure (ordinary,window.pos)
        else if kept.all id && !origins.isEmpty then
          let alt ← mirrorPath v input ordinary text strings active window start layers origins
          pure (alt,window.pos)
        else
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
  let expected := replacedStrings refs oldTag needed value
  need ((← target.dynamicStrings out) == expected && (← runtimeStrings target out) == expected)
    "replacement readback differs"
  if let some source := defs then
    need (source.retained (← target.versionDefinitions out)) "version-definition readback differs"
  return out

def setClassPath (input : ByteArray) (text : ByteArray) (force : Bool)
    (interp : Option ByteArray) (page : Nat) (keepOld : Bool) : Except String ByteArray := do
  let v ← view input
  let refs ← v.dynamicStrings input
  if refs.any (fun (t,_) => t == 15 || t == 29) then
    let source ← match interp with
      | some ip => if ip.isEmpty then pure input else v.setInterpreter input ip
      | none => pure input
    let tag := if force then 15 else 29
    match replaceSlot source text force page with
    | .ok out => return out
    | .error why => unless appendedPath refs tag text do throw why
    let out ← insertDynamicString source text tag false none page keepOld true
    retainedPathStorage (← view source) (← view out) source out
    return out
  else insertPath input text force interp page keepOld

end Patchelf.Elf.ClassView
