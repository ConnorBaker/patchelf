import Patchelf.Elf.ClassPathSlot
namespace Patchelf.Elf.ClassView.Staged
/-- Original section, program and spelling selections consumed by a fitted replacement. -/
structure SlotPlan where
  view : View
  dynamic : Section
  pool : Section
  strings : ByteArray
  active : Array (Nat × Nat)
  index : Nat
  start : Nat
  length : Nat
  oldTag : Nat
  tag : Nat
  refs : Array (Nat × ByteArray)
  roles : List (Array (Nat × ByteArray))
  definitions : Option VersionDefinitions
  mips : Bool
  alternatives : Bool
  writable : Bool
  shared : Bool
  window : Span

/-- A successful unchanged request returns none. Reads are delayed until their original bind. -/
def prepareAt (input text : ByteArray) (force : Bool) (needed : Option ByteArray)
    (versionedMips : Bool) (v : View) (sourceRefs : Unit → Except String (Array (Nat × ByteArray)))
    (sourceRoles : Unit → Except String (List (Array (Nat × ByteArray)))) : Except String (Option SlotPlan) := do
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
      if (agreeI386Strings input).isOk then return none
    else if (checkSetStringRoles input input text tag []).isOk then return none
  need (oldTag == tag || (v.i386Pages input).isSome) "path-tag conversion requires the dynamic table writer"
  need (!(v.section input ".note.nixos.ldcache").isOk) "cache invalidation required"
  need (dyn.link == ds && ds != v.names && (← v.backing input pool.addr pool.file.len) == pool.file)
    "string pool ownership differs"
  let refs ← sourceRefs ()
  let roles ← sourceRoles ()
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
  return some ⟨v,dyn,pool,strings,active,i,start,old.size,oldTag,tag,refs,roles,defs,
    mips,alternatives,writable,sharedString,window⟩

def prepareSlot (input text : ByteArray) (force : Bool) (needed : Option ByteArray)
    (mips : Bool) : Except String (Option SlotPlan) := do
  let v ← view input
  prepareAt input text force needed mips v (fun _ => v.dynamicStrings input) (fun _ => v.stringRoles input)

/-- The fitting replacement profile checks every physical DYNAMIC string owner
    and every linked symbol name. Unknown linked users
    require the allocating writer or another interpretation of their references. -/
def replaceSlot (input : ByteArray) (text : ByteArray) (force : Bool) (page : Nat := 4096)
    (needed : Option ByteArray := none) (versionedMips : Bool := false) : Except String ByteArray := do
  let some plan ← prepareSlot input text force needed versionedMips | return input
  let ⟨v,dyn,pool,strings,active,i,start,length,oldTag,tag,refs,roles,defs,
    mips,alternatives,writable,sharedString,window⟩ := plan
  let physical := v.format.dynamic
  let roleEffect := fun (visible : ByteArray) => roles.map fun rows =>
    match needed with
    | some name => replacedStrings rows 1 (some name) visible
    | none => rows.map fun (k,val) => if pathTag k then (tag,visible) else (k,val)
  let ordinary ← if mips then do
    need (writable && !sharedString) "shared MIPS path slot"
    let reads ← mipsFitReads v input dyn pool window
    let patch := rewritePathRange (window.bytes input) 0 length text
    DynamicRows.write input [(window,patch)] (reads.filter (·.overlaps window))
  else pure (if writable then rewritePathRange input window.pos (window.pos+length) text else input)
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

end Patchelf.Elf.ClassView.Staged
