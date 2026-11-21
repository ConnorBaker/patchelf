module
public import Patchelf.Elf.PathSymbolNames
public import Patchelf.Elf.PathIndexAssignments
public import Patchelf.Elf.ClassDynamicRows
public import Patchelf.Elf.PathDynamicAdvance
public import Patchelf.Elf.SectionDisplacement
public import Patchelf.Elf.ClassObjects
public import Patchelf.Elf.ResolutionCache
public import Patchelf.Elf.PathVersionNeeds
@[expose] public section
namespace Patchelf.Elf.ClassView.MappedPathSet
open StoredNeeded

/-- One requested path per elected role, independently of its physical slot. -/
def paths (refs : PathStrings) := refs.filter (fun r => pathTag r.1)
structure Plan where
  format : Format
  sites : Array PathIndex
  fixed : Words
  reads : List Span

/-- Exempt only a record's own enrolled value cell. An overlapping unrelated
symbol record still retains every other byte through its own acquisition. -/
def symbolFrame (f : Format) (area : Span) (fields : List Span) : List Span :=
  if fields.isEmpty then [area] else
    (List.range (area.len/f.symbol.size)).flatMap (fun i =>
      let row := Span.mk (area.pos+i*f.symbol.size) f.symbol.size
      let value := f.symbol.locate .value row.pos
      if fields.contains value then outsideFields row [value] else [row]) ++
    [⟨area.pos+area.len/f.symbol.size*f.symbol.size,area.len%f.symbol.size⟩]

/-- Reuse one old path slot; stably compact only additional path occurrences. -/
def role (src : ByteArray) (v : View) (r : PathNameRole) (linked : Bool) (tag : Nat)
    (protectPool : Bool := true) (retainAbsent : Bool := false) (mutableFields : List Span := [])
    (symbolFields : List Span := []) (counted : Option ByteArray := none) : Except String (Array PathIndex × Words × List Span) := do
  let f := v.format
  let count := r.rows.size
  let rowAt := fun i => if linked then pure (Span.mk (r.extent.pos+i*f.dynamic.size) f.dynamic.size)
    else v.runtimeOrigin (some r.layers) src (r.extent.pos+i*f.dynamic.size) f.dynamic.size
  need (r.extent.len % f.dynamic.size == 0 && (count+1)*f.dynamic.size ≤ r.extent.len)
    "incomplete path table"
  let first := r.rows.findIdx? (fun row => pathTag row.1)
  let mut fixed := []
  let mut keep := 0
  let mut site := none
  for (row,i) in r.rows.zipIdx do
    if pathTag row.1 then
      if first != some i then continue
      let base := (← rowAt keep).pos
      let cell := f.dynamic.locate .value base
      site := some (PathIndex.mk cell ⟨r.pool⟩ row.2 (if linked then counted else none))
      let t := f.dynamic.locate .tag base
      fixed := (t,encode f t.len tag)::fixed
    else
      fixed := (← rowAt keep,(← rowAt i).bytes src)::fixed
    keep := keep+1
  if first.isNone && !retainAbsent then
    need ((count+2)*f.dynamic.size ≤ r.extent.len &&
      f.field src f.dynamic (← rowAt (count+1)).pos .tag == 0)
      "no following DYNAMIC terminator"
    let base := (← rowAt keep).pos
    let cell := f.dynamic.locate .value base
    site := some (PathIndex.mk cell ⟨r.pool⟩ (f.read src cell.pos cell.len) (if linked then counted else none))
    let t := f.dynamic.locate .tag base
    fixed := (t,encode f t.len tag)::fixed
    keep := keep+1
  let stop := f.dynamic.locate .tag (← rowAt keep).pos
  fixed := (stop,encode f stop.len 0)::fixed
  let mut reads := []
  if !linked then
    let poolAddr ← dynamicValue r.rows 5 "ambiguous runtime pool" "missing runtime pool"
    reads := outsideFields ⟨r.phtOrigin,v.pht.len⟩ mutableFields
    if protectPool then
      reads := (← v.runtimeOrigin (some r.layers) src poolAddr r.pool.size)::reads
    if !r.symbols.isEmpty then
      let syms ← dynamicValue r.rows 6 "ambiguous runtime symbols" "missing runtime symbols"
      for names in r.symbols do
        if !names.isEmpty then
          reads := symbolFrame f (← v.runtimeOrigin (some r.layers) src syms (names.size*f.symbol.size)) symbolFields ++ reads
  return (site.toArray,fixed,reads)

def prepare (src : ByteArray) (source : PathNameSource) (tag : Nat)
    (protectPools : Bool := true) (retainAbsent : Bool := false) (mutableFields : List Span := [])
    (symbolFields : List Span := []) (counted : Option ByteArray := none) : Except String Plan := do
  need (tag == 15 || tag == 29) "expected a path tag"
  let v := source.view
  let mut sites := #[]
  let mut fixed := []
  let mut reads := [v.ehdr] ++ outsideFields v.pht mutableFields ++ outsideFields v.sht mutableFields
  for (sec,i) in v.sections.zipIdx do
    let ownedPool := !protectPools && sec.kind == 3 && v.sections.any (fun dyn => dyn.kind == 6 && dyn.link == i)
    if sec.kind != 6 && sec.kind != 8 && !ownedPool then
      reads := (if sec.kind == 2 || sec.kind == 11 then symbolFrame v.format sec.file symbolFields
        else [sec.file]) ++ reads
  for ph in v.segments do
    if ![0,1,2,0x6474e552].contains ph.kind then reads := ph.file::reads
  for r in source.linked do
    let (s,w,rs) ← role src v r true tag protectPools retainAbsent mutableFields symbolFields counted
    sites := sites ++ s; fixed := fixed ++ w; reads := reads ++ rs
  for (_,roles) in source.worlds do
    for r in roles do
      let (s,w,rs) ← role src v r false tag protectPools retainAbsent mutableFields symbolFields counted
      sites := sites ++ s; fixed := fixed ++ w; reads := reads ++ rs
  need (!sites.isEmpty) "no elected dynamic table"
  return ⟨v.format,sites,fixed,reads⟩

def stored (src : ByteArray) (source : PathNameSource) (tag : Nat) (text : ByteArray)
    (presentEmpty : Bool := false) (counted : Option ByteArray := none) : Except String ByteArray := do
  let p ← prepare src source tag true (text.isEmpty && !presentEmpty) (counted := counted)
  let some first := p.sites[0]? | throw "missing path index"
  let some (out,_) ← assignPathIndices p.format src text p.sites first.field first.old
    (fun _ => true) p.fixed p.reads | throw "requested path absent from an elected pool"
  retainRuntimeRelocations src out
  return out

end Patchelf.Elf.ClassView.MappedPathSet

namespace Patchelf.Elf.ClassView.MappedPathSet

def mapStrings (f : PathStrings → PathStrings) (m : PathNameMeaning) : PathNameMeaning :=
  {m with linked := m.linked.map f
          worlds := m.worlds.map fun (page,roles) => (page,roles.map f)}

/-- Path/nonpath interleaving is outside this request; order inside each group remains. -/
def normalize : PathNameMeaning → PathNameMeaning :=
  mapStrings fun refs => refs.filter (fun r => !pathTag r.1) ++ paths refs

/-- Explicit semantic Some always creates one present path, even for empty text. -/
def someMeaning (before : PathNameMeaning) (text : ByteArray) (force : Bool) : PathNameMeaning :=
  mapStrings (fun refs => refs.filter (fun r => !pathTag r.1) ++
    #[(if force then 15 else 29,some text)]) before

/-- The ordinary empty command leaves an absent role absent; present roles get
one present-empty path. Nonempty requests are the ordinary semantic Some. -/
def setMeaning (before : PathNameMeaning) (text : ByteArray) (force : Bool) : PathNameMeaning :=
  mapStrings (fun refs => refs.filter (fun r => !pathTag r.1) ++
    if text.isEmpty && (paths refs).isEmpty then #[] else #[(if force then 15 else 29,some text)]) before

/-- Retain ordered numeric policies and other roles. String indices and their pool
coordinates are interpreted by the full string/name observer instead. -/
def policies (s : PathNameSource) :=
  let retain := fun r : PathNameRole => r.rows.filterMap fun (tag,value) =>
    if [5,10].contains tag || r.strings.any (fun string => string.1 == tag) then none
    else some (tag, if [3,4,6,7,12,13,17,23,25,26,32,34,36,
      0x6ffffef5,0x6ffffff0,0x6ffffffc,0x6ffffffe].contains tag then 0 else value)
  (s.linked.map retain, s.worlds.map fun (page,roles) => (page,roles.map retain))

/-- A local hidden whole-DYNAMIC binding is interpreted through the already
acquired dynamic roles. A separate opaque alias is never discharged by it. -/
def structuredObject (src : ByteArray) (source : PathNameSource) (table row : Nat) : Bool := Id.run do
  let v := source.view
  let f := v.format
  let some tab := v.sections[table]? | return false
  let sym := f.field src f.symbol (tab.file.pos+row*f.symbol.size)
  if sym .info % 16 != 1 || sym .info / 16 != 0 || sym .flags % 4 != 2 then return false
  if sym .link == 0 || sym .link ≥ 0xff00 || sym .fileSize == 0 then return false
  let some owner := v.sections[sym .link]? | return false
  if owner.kind != 6 || owner.addr != sym .value || !source.linked.any (fun role => role.extent == owner.file) then return false
  let area := Span.mk (sym .value) (sym .fileSize)
  if source.worlds.isEmpty then return area == ⟨owner.addr,owner.file.len⟩
  return source.worlds.all fun (_,roles) => roles.any (fun role => role.extent == area)

def structuredObjects (src : ByteArray) (source : PathNameSource) : List (Nat × Nat) := Id.run do
  let mut out := []
  for (tab,i) in source.view.sections.zipIdx do
    if tab.kind == 2 || tab.kind == 11 then
      for j in [:tab.file.len/source.view.format.symbol.size] do
        if structuredObject src source i j then out := (i,j)::out
  return out

def runtimeObjects (src : ByteArray) (source : PathNameSource) (role : PathNameRole) :
    Except String (List ObjectLocation) := do
  let v := source.view
  let f := v.format
  let count := role.symbols.foldl (fun n names => max n names.size) 0
  if count == 0 then return []
  let addr ← dynamicValue role.rows 6 "ambiguous object symbols" "missing object symbols"
  let bytes ← v.runtimeBytes (some role.layers) src addr (count*f.symbol.size)
  let mut objects := []
  for j in [:count] do
    let sym := f.field bytes f.symbol (j*f.symbol.size)
    let len := sym .fileSize
    let index := sym .link
    if sym .info % 16 != 1 || len == 0 || index == 0 || index ≥ 0xff00 then continue
    let addr := sym .value
    need (addr+len ≤ 256^f.word) "runtime object extent overflow"
    objects := ⟨0,j,none,⟨addr,len⟩⟩::objects
  return objects

/-- Initial runtime object storage is elected solely from the role's own symbol
rows and loaded image; no SHT owner is consulted. Addresses are acquisition
resources, not part of the returned payload observation. -/
def runtimeObjectValues (src : ByteArray) (source : PathNameSource) (role : PathNameRole) := do
  let actual ← runtimeObjects src source role
  objectValues source.view src role.layers actual

/-- The observed object payloads and the byte protection used by path placement
acquire the same declared file locations and independent symbol-value ranges. -/
def pathObjects (src : ByteArray) (source : PathNameSource) : Except String (List ObjectLocation) := do
  return (← objectLocationsAt true source.view src (256^source.view.format.word) false
    (structuredObject src source)).filter (·.file.isSome)

abbrev InitialObjectMeaning := (List (Nat × Nat × Option ByteArray) × List (Nat × List (List ObjectValue × List ObjectValue)))

def initialObjectsAt (src : ByteArray) (source : PathNameSource) : Except String InitialObjectMeaning := do
  let objects ← pathObjects src source
  for obj in objects do
    need (obj.file.all (·.within src.size)) "object outside source file"
  let linked := (objects.map fun obj => (obj.table,obj.symbol,obj.file.map (·.bytes src))) ++
    (structuredObjects src source).map (fun (table,row) => (table,row,none))
  let worlds ← source.worlds.mapM fun (page,roles) => do
    let values ← roles.mapM fun role => do
      let declared ← objectValues source.view src role.layers objects
      let actual ← runtimeObjectValues src source role
      return (declared,actual)
    pure (page,values)
  return (linked,worlds)

def initialObjects (src : ByteArray) : Except String InitialObjectMeaning := do
  let some source ← pathNameSource src | return ([],[])
  initialObjectsAt src source

/-- Compare the original symbol table identities at a cache-section erasure.
Only declared symbol table indices follow this erasure. Runtime symbols
remain identified by the independently acquired dynamic table. -/
def retainObjectValues (src out : ByteArray) (old current : InitialObjectMeaning) : Except String Unit := do
  if old == current then return
  let message := "initial object data changed"
  let .ok parsed := parse src | throw message
  let .ok (some (note, some _)) := ResolutionCache.cacheOwner src parsed.elf | throw message
  let .ok (clean, _) := ResolutionCache.removeWithProgramMap src parsed.elf | throw message
  let cv ← view clean
  let tv ← view out
  need (cv.format == tv.format && cv.sht.bytes clean == tv.sht.bytes out) message
  let .ok kept := retainedNotes clean | throw message
  let .ok () := (NoteFrame.common kept).check out | throw message
  let .ok [] := tv.runtimeCacheNotes out | throw message
  let adjust := fun i => if i > note then i - 1 else i
  let linked := old.1.map fun (i, v) => (adjust i, v)
  let worlds := old.2.map fun (page, roles) =>
    (page, roles.map fun (declared, actual) => (declared.map (fun (i, v) => (adjust i, v)), actual))
  need ((linked, worlds) == current) message

def retainChanged (src out : ByteArray) : Except String Unit :=
  if out == src then pure () else do
    retainRuntimeRelocations src out
    retainObjectValues src out (← initialObjects src) (← initialObjects out)

def hasRequestRole (source : PathNameSource) (text : ByteArray) : Bool :=
  text.isEmpty || !source.linked.isEmpty || source.worlds.any (fun (_,rs) => !rs.isEmpty)

def checkElected (src : ByteArray) (source target : PathNameSource) (text : ByteArray) (force : Bool)
    (out : ByteArray) (presentEmpty : Bool := false) : Except String ByteArray := do
  need (hasRequestRole source text) "no acquired DYNAMIC for requested path"
  need (normalize target.meaning == (if presentEmpty then someMeaning source.meaning text force
    else setMeaning source.meaning text force))
    "requested path or retained symbol/string meaning changed"
  need (policies target == policies source) "retained dynamic policy changed"
  retainChanged src out
  PathVersionNeeds.check src source out target
  return out

def check (src : ByteArray) (source : PathNameSource) (text : ByteArray) (force : Bool)
    (out : ByteArray) (presentEmpty : Bool := false) : Except String ByteArray := do
  need (hasRequestRole source text) "no acquired DYNAMIC for requested path"
  let some target ← pathNameSource out | throw "missing emitted path/name roles"
  checkElected src source target text force out presentEmpty

/-- The finite source demand set reserves every occurrence of each elected
retained spelling, including nonzero empty names. This is conservative when
an equal unreferenced spelling exists elsewhere in the same pool. -/
def spellingReads (pool : ByteArray) (names : List ByteArray) : List Span := Id.run do
  let mut reserved : List Span := [⟨0,1⟩]
  for name in names.eraseDups do
    let bytes := name.push 0
    for i in [:pool.size] do
      if pool.extract i (i+bytes.size) == bytes then reserved := ⟨i,bytes.size⟩::reserved
  return reserved

def spellingIndex (pool text : ByteArray) (names : List ByteArray) (extra : List Span := []) : Option Nat :=
  let reserved := spellingReads pool names ++ extra
  (List.range (pool.size+1)).find? fun i =>
    i+text.size+1 ≤ pool.size && reserved.all (fun span =>
      !(Span.mk i (text.size+1)).overlaps span ||
      (List.range (text.size+1)).all (fun j =>
        !(span.pos ≤ i+j && i+j < span.pos+span.len) || pool[i+j]? == (text.push 0)[j]?))

def supported (source : PathNameSource) (needs : Bool := false) : Bool :=
  let role := fun (r : PathNameRole) => r.rows.all fun (tag,_) =>
    (tag ≤ 37) || [0x6ffffef5,0x6ffffff9,0x6ffffffa,0x6ffffffb].contains tag ||
    (needs && [0x6ffffffe,0x6fffffff,0x6ffffff0].contains tag) ||
    r.strings.any (fun string => string.1 == tag)
  source.linked.all role && source.worlds.all (fun (_,rs) => rs.all role)

def roleNames (source : PathNameSource) (r : PathNameRole) (paths : Bool) : List ByteArray :=
  (source.symbols.toList.flatMap fun ns => ns.toList.filterMap id) ++
  r.symbols.toList.flatMap (fun ns => ns.toList.filterMap id) ++
  r.strings.toList.filterMap (fun (tag,name) => if !paths && pathTag tag then none else name)

def bounded (source : PathNameSource) : Bool :=
  let role := fun r : PathNameRole => r.pool.size ≤ 512 && (roleNames source r true).length ≤ 128
  source.linked.all role && source.worlds.all (fun (_,rs) => rs.all role)

/-- Enumerate actual pool occurrences; coincident section coordinates never
identify their numeric owners. Each elected pool is checked independently. -/
def pools (src : ByteArray) (source : PathNameSource) : Except String (List (PathNameRole × Span)) := do
  let v := source.view
  let mut out := []
  for role in source.linked do
    for dyn in v.sections do
      if dyn.kind == 6 && dyn.file == role.extent then
        let some pool := v.sections[dyn.link]? | throw "invalid cleanup pool link"
        if pool.file.bytes src == role.pool then out := (role,pool.file)::out
  for (_,roles) in source.worlds do
    for role in roles do
      let addr ← dynamicValue role.rows 5 "ambiguous cleanup pool" "missing cleanup pool"
      let area ← v.runtimeOrigin (some role.layers) src addr role.pool.size
      need (area.bytes src == role.pool) "cleanup pool origin differs"
      out := (role,area)::out
  return out

def objectProtectionAt (src : ByteArray) (source : PathNameSource) (areas : Except String (List Span)) : Except String (List Span) := do
  let objects ← pathObjects src source
  let mut reads := objects.filterMap (·.file)
  let areas ← areas
  for (_,roles) in source.worlds do
    for role in roles do
      let actual ← runtimeObjects src source role
      reads := actual.filterMap (·.file) ++
        (← mappedObjectReads role.layers src.size ((objects ++ actual).map (·.memory)) areas) ++ reads
  return reads

def objectProtection (src : ByteArray) (source : PathNameSource) : Except String (List Span) := do
  objectProtectionAt src source (List.map Prod.snd <$> pools src source)

def relativeReads (area : Span) (reads : List Span) : List Span :=
  reads.filterMap fun r =>
    if area.overlaps r then
      let lo := max area.pos r.pos
      some ⟨lo-area.pos,min (area.pos+area.len) (r.pos+r.len)-lo⟩
    else none

/-- A resolved GNU version reference designates one spelling through its first NUL. -/
def versionNameSpan (pool : Span) (index : Nat) (name : ByteArray) : Span :=
  ⟨pool.pos+index,name.size+1⟩

def versionNameSpans (pool : Span) (index : Nat) (provider : ByteArray)
    (req : Nat × List (Nat × StoredNeeded.Auxiliary)) : List Span :=
  versionNameSpan pool index provider :: req.2.map fun (i,a) => versionNameSpan pool i a.2.2.2.1

/-- Map the selected version record bytes individually, including records split
    across LOAD origins. Pool indices select provider and auxiliary C strings. -/
def versionRoleReads (v : View) (src : ByteArray) (layers : List LoadPages) (rows : Array (Nat × Nat))
    (strings : ByteArray) (count : Nat) (previous : List Span) : Except String (List Span) := do
  let entries ← MappedRequirements.demandRows v src layers rows strings
  let mut reads := previous
  let mut spans := []
  if !entries.isEmpty then
    let addr ← dynamicValue rows 5 "ambiguous pool" "missing pool"
    let pool ← v.runtimeOrigin (some layers) src addr strings.size
    for e in entries do
      reads := versionNameSpans pool e.providerIndex e.provider e.occurrences ++ reads
      spans := e.reads ++ spans
  if rows.any (·.1 == 0x6ffffff0) then
    let addr ← dynamicValue rows 0x6ffffff0 "ambiguous VERSYM" "missing VERSYM"
    let _ ← v.runtimeBytes (some layers) src addr (count*2)
    spans := ⟨addr,count*2⟩::spans
  for span in spans do
    for j in [:span.len] do
      if let some off ← initialOffset layers src.size (span.pos+j) then
        reads := ⟨off,1⟩::reads
  return reads

/-- Original version records and their resolved names constrain fitted pool writes.
    Each runtime byte keeps its own elected page origin, including split records. -/
def versionResources (src : ByteArray) (source : PathNameSource) :
    Except String (List Span) := do
  let mut reads := (← PathVersionNeeds.sectionsWith versionNameSpans src source.view).flatten.flatten
  for (_,roles) in source.worlds do
    for role in roles do
      let count := role.symbols.foldl (fun n syms => max n syms.size) 0
      reads ← versionRoleReads source.view src role.layers role.rows role.pool count reads
  return reads

/-- Assign the mode of each independently elected path row and the chosen pool patch.
Each table keeps its own other fields, even where they alias another role's tag. -/
def writeVersionMode (src : ByteArray) (s : PathNameSource) (area span : Span) (patch : ByteArray)
    (tables : List (PathNameRole × Span)) (frames : List Span) (tag : Nat) : Except String ByteArray := do
  need (tag == 15 || tag == 29) "expected search-path mode"
  let v := s.view
  let mut cells := []
  let mut reads := outsideFields area [span] ++ frames
  for (role,extent) in tables do
    let some i := role.rows.findIdx? (fun row => pathTag row.1) | throw "missing selected path tag"
    let cell := v.format.dynamic.locate .tag (extent.pos+i*v.format.dynamic.size)
    need (role.rows[i]?.map Prod.fst == some (v.format.read src cell.pos cell.len)) "path tag backing differs"
    cells := cell::cells
    reads := outsideFields extent [cell] ++ reads
  let fields := cells.eraseDups
  let support := span::fields
  reads := (← objectProtectionAt src s (.ok support)) ++ reads
  for (_,roles) in s.worlds do
    for role in roles do
      for (addr,len,sites) in ← v.observeRelocationRows src (some role.layers) role.rows
          (fun _ a t operands => (a,t.records.size,operands)) do
        if len != 0 then reads := (← v.runtimeOrigin (some role.layers) src addr len)::reads
        reads := (sites.flatten.toList.filterMap id).map (fun pos => ⟨pos,1⟩) ++ reads
  let words := (span,patch)::fields.map fun cell => (cell,StoredNeeded.encode v.format cell.len tag)
  DynamicRows.write src words (reads.filter (fun r => support.any (·.overlaps r)) |>.eraseDups)

/-- Original path support, realized bytes and observations used to authorize that write. -/
structure VersionSlot (src : ByteArray) where
  stop : Nat
  span : Span
  bytes : ByteArray
  reads : List Span
  tags : List Nat
  licensed : StoredNeeded.Licensed src [(span,bytes)] reads
  convert : Nat → Except String ByteArray

/-- The returned patch and the supports of its actual source version readings. -/
structure SlotFrom (area : Span) (index : Nat) (old text : ByteArray) (slot : VersionSlot src) : Prop where
  shape : slot.span = ⟨area.pos + index, old.size + 1⟩
  patch : slot.bytes = rewritePathRange (slot.span.bytes src) 0 slot.stop text
  cap : slot.stop ≤ old.size ∧ (text.size ≤ old.size → text.size ≤ slot.stop)
  enrolled : ∃ s rs, pathNameSource src = .ok (some s) ∧ versionResources src s = .ok rs ∧
    ∀ q ∈ rs, q ∈ slot.reads ∨ q.overlaps slot.span = false

/-- Authority to overwrite one original spelling in noncanonical versioned files.
    Each source role supplies its pool, references, table reads and object payloads. -/
def versionSlotFrom (src : ByteArray) (area : Span) (index : Nat) (old text : ByteArray) : Except String { slot : VersionSlot src // SlotFrom area index old text slot } := do
  let ⟨root, rooted⟩ ← StoredNeeded.marked (pathNameSource src)
  let some s := root | throw "unsupported versioned path source"
  need (supported s true && index > 0) "uninterpreted versioned path consumer"
  let roles ← pools src s
  need (!roles.isEmpty && roles.all (fun (r,p) => p == area && r.pool[index-1]? == some 0 &&
    (r.rows.filter (fun row => pathTag row.1)).map Prod.snd == #[index] &&
    (StringTable.mk r.pool).lookup index == some old)) "versioned path coordinates differ"
  let span := Span.mk (area.pos+index) (old.size+1)
  let ⟨resources, elected⟩ ← StoredNeeded.marked (versionResources src s)
  let frames := (← prepare src s 29 false).reads ++ resources
  let objects ← objectProtectionAt src s (.ok [span])
  let mut tables := s.linked.toList.map (fun r => (r,r.extent))
  for (_,rs) in s.worlds do
    for r in rs do
      tables := (r,← s.view.runtimeOrigin (some r.layers) src r.extent.pos r.extent.len)::tables
  let base := tables.map Prod.snd ++ frames ++ objects
  let add (r : Span) (xs : {xs : List Span // ∀ q ∈ resources, q ∈ xs}) :
      {xs : List Span // ∀ q ∈ resources, q ∈ xs} :=
    ⟨r :: xs.val, fun q h => List.mem_cons_of_mem _ (xs.property q h)⟩
  let mut reads : {xs : List Span // ∀ q ∈ resources, q ∈ xs} :=
    ⟨base, fun q h => by simp [base,frames,h]⟩
  for (r,_) in roles do
    for name in roleNames s r false do
      if name.size ≤ old.size && old.extract (old.size-name.size) old.size == name then
        reads := add ⟨span.pos+old.size-name.size,name.size+1⟩ reads
  need (reads.val.all (fun r => r.within src.size)) "versioned read exceeds source"
  let required := reads.val.filter (·.overlaps span)
  let before := span.bytes src
  -- Preserve the tail from the first observable byte that clearing would change.
  -- Bytes inside the requested spelling and terminator must still satisfy every read.
  let stop : {k : Nat // k ≤ old.size ∧ (text.size ≤ old.size → text.size ≤ k)} := if text.size ≤ old.size then Id.run do
    for hi : i in [text.size+1:old.size] do
      let pos := span.pos+i
      if before[i]? != some 88 && required.any (fun r => r.pos ≤ pos && pos < r.pos+r.len) then
        return ⟨i, Nat.le_of_lt hi.2.1, fun _ => Nat.le_trans (Nat.le_succ _) hi.1⟩
    return ⟨old.size, Nat.le_refl _, id⟩
    else ⟨old.size, Nat.le_refl _, id⟩
  let patch := rewritePathRange before 0 stop.val text
  let tags := roles.flatMap fun (r,_) => (r.rows.filter (fun row => pathTag row.1)).toList.map Prod.fst
  if h : StoredNeeded.Licensed src [(span,patch)] required then
    return ⟨⟨stop.val,span,patch,required,tags.eraseDups,h,
      writeVersionMode src s area span patch tables (required ++ frames)⟩,rfl,rfl,stop.property, s, resources,
      rooted, elected, by
        intro q hq
        by_cases overlap : q.overlaps span
        · left
          exact List.mem_filter.mpr ⟨reads.property q hq, overlap⟩
        · exact Or.inr (Bool.eq_false_iff.mpr overlap)⟩
  throw "versioned spelling shares changed bytes"

def versionSlot (src : ByteArray) (area : Span) (index : Nat) (old text : ByteArray) : Except String (VersionSlot src) :=
  Subtype.val <$> versionSlotFrom src area index old text

/-- Reuse source pool space outside all elected string/name demands. -/
def spellingPlan (src : ByteArray) (source : PathNameSource) (text : ByteArray)
    (force : Bool) : Except String (StoredNeeded.Words × List Span) := do
  need (supported source true && bounded source) "short spelling requires bounded supported consumers"
  let versionReads ← versionResources src source
  let v := source.view
  let objectReads := (← objectProtection src source) ++ versionReads
  let mut words := []
  for (_,roles) in source.worlds do
    for role in roles do
      let addr ← dynamicValue role.rows 5 "ambiguous pool" "missing pool"
      let pool ← v.runtimeOrigin (some role.layers) src addr role.pool.size
      let some index := spellingIndex role.pool text (roleNames source role false) (relativeReads pool objectReads) | throw "no reusable runtime spelling"
      words := (⟨pool.pos+index,text.size+1⟩,text.push 0)::words
  for role in source.linked do
    for dyn in v.sections do
      if dyn.kind == 6 && dyn.file == role.extent then
        let some pool := v.sections[dyn.link]? | throw "invalid linked string pool"
        let some index := spellingIndex role.pool text (roleNames source role false) (relativeReads pool.file objectReads) | throw "no reusable linked spelling"
        words := (⟨pool.file.pos+index,text.size+1⟩,text.push 0)::words
  need (!words.isEmpty) "no reusable spelling"
  let p ← prepare src source (if force then 15 else 29) false
  return (words,p.reads ++ objectReads)

def rewriteSpelling (src : ByteArray) (source : PathNameSource) (text : ByteArray)
    (force : Bool) : Except String ByteArray := do
  let (words,reads) ← spellingPlan src source text force
  DynamicRows.write src words reads

/-- Applicability here consumes only the original source plan and byte authority.
    The later index assignment and whole public operation are separate obligations. -/
theorem rewriteSpelling_useful
    (planned : spellingPlan src source text force = .ok (words,reads))
    (license : StoredNeeded.Licensed src words reads) :
    rewriteSpelling src source text force = .ok (StoredNeeded.emit src words) ∧
      ∀ area ∈ reads, area.bytes (StoredNeeded.emit src words) = area.bytes src := by
  constructor
  · simp only [rewriteSpelling,planned,Bind.bind,Except.bind,DynamicRows.write_useful license]
  · exact fun _ member => StoredNeeded.emit_read license member

def shortened (src : ByteArray) (source : PathNameSource) (text : ByteArray)
    (force : Bool) : Except String ByteArray := do
  let out ← rewriteSpelling src source text force
  let some fresh ← pathNameSource out | throw "missing rewritten roles"
  stored out fresh (if force then 15 else 29) text

/-- Permission is sourced from the current file's independent table/payload
reads and inclusive first-NUL support. Only designated old path bytes are scrubbed. -/
def cleanup (original : ByteArray) (before : PathNameSource) (current : ByteArray)
    (external : List Span := []) :
    Except String ByteArray := do
  let some target ← pathNameSource current | throw "missing cleanup roles"
  if !(supported before && supported target && bounded before && bounded target) then return current
  let p ← prepare current target 29 false
  let mut reads := p.reads ++ external ++ (← objectProtection current target)
  for (role,area) in ← pools current target do
    for span in spellingReads role.pool (roleNames target role true) do
      reads := ⟨area.pos+span.pos,span.len⟩::reads
  for role in target.linked do reads := role.extent::reads
  for (_,roles) in target.worlds do
    for role in roles do
      for i in [:role.rows.size+1] do
        reads := (← target.view.runtimeOrigin (some role.layers) current
          (role.extent.pos+i*target.view.format.dynamic.size) target.view.format.dynamic.size)::reads
  let oldPools ← pools original before
  let newPools ← pools current target
  let mut occurrences : List (ByteArray × Span) := []
  for (role,area) in oldPools do
    for (tag,index) in role.rows do
      if !pathTag tag then continue
      let some old := (StringTable.mk role.pool).lookup index | continue
      occurrences := (old,⟨area.pos+index,old.size⟩)::occurrences
  -- A corresponding elected pool may copy the old prefix to another location.
  -- Enroll only its source-indexed, byte-equal complete old occurrence.
  if oldPools.length == newPools.length then
    for ((oldRole,_),(newRole,area)) in oldPools.zip newPools do
      for (tag,index) in oldRole.rows do
        if !pathTag tag then continue
        let some old := (StringTable.mk oldRole.pool).lookup index | continue
        if newRole.pool.extract index (index+old.size+1) == old.push 0 then
          occurrences := (old,⟨area.pos+index,old.size⟩)::occurrences
  let mut words := []
  for (old,area) in occurrences do
    let mut start := none
    for i in [:old.size+1] do
      let pos := area.pos+i
      let clear := i < old.size && pos < current.size && current[pos]? == old[i]? &&
        !reads.any (fun r => r.pos ≤ pos && pos < r.pos+r.len)
      if clear then start := some (start.getD pos)
      else if let some lo := start then
        let span := Span.mk lo (pos-lo)
        let bytes := rewritePathRange (span.bytes current) 0 span.len
          (ByteArray.mk (Array.replicate (span.len+1) 0))
        words := (span,bytes)::words
        start := none
  DynamicRows.write current words reads

def finish (src : ByteArray) (source : PathNameSource) (text : ByteArray) (force : Bool)
    (candidate : ByteArray) (recover : Option (ByteArray → Except String ByteArray) := none) : Except String ByteArray := do
  let out := (cleanup src source candidate).toOption.getD candidate
  let inspect := check src source text force
  match inspect out with
  | .ok result => return result
  | .error first =>
    if let some alternative := recover then
      if let .ok result := alternative out >>= inspect then return result
    throw first

/-- The old ordinary implementation remains a candidate; it cannot discharge its
own retained-observation obligation merely by producing bytes. -/
def chooseSet (src : ByteArray) (source : Option PathNameSource) (text : ByteArray)
    (force : Bool) (ordinary : Except String ByteArray)
    (recover : Option (ByteArray → Except String ByteArray) := none) : Except String ByteArray := do
  let some source := source | ordinary
  if let .ok same := check src source text force src then return same
  let finishCandidate := fun out => finish src source text force out recover
  match ordinary >>= finishCandidate with
  | .ok out => return out
  | .error _ =>
    match stored src source (if force then 15 else 29) text >>= finishCandidate with
    | .ok out => return out
    | .error _ => shortened src source text force >>= finishCandidate

/-- A bounded storage realization; full raw windows in loaded pools are a
realization resource, while their requested observation stops at the first NUL. -/
def rawSpelling (src : ByteArray) (source : PathNameSource) (raw : ByteArray)
    (force : Bool) : Except String ByteArray := do
  need (supported source && bounded source) "raw spelling requires bounded supported consumers"
  let visible := raw.extract 0 (raw.data.findIdx (· == 0))
  let objectReads ← objectProtection src source
  let mut words := []
  for (role,area) in ← pools src source do
    let some index := spellingIndex role.pool raw (roleNames source role false) (relativeReads area objectReads) |
      throw "no safe counted spelling"
    words := (⟨area.pos+index,raw.size+1⟩,raw.push 0)::words
  let p ← prepare src source (if force then 15 else 29) false
  let out ← DynamicRows.write src words (p.reads ++ objectReads)
  let some fresh ← pathNameSource out | throw "missing counted spelling roles"
  let p ← prepare out fresh (if force then 15 else 29) true false (counted := some raw)
  let sites := p.sites
  let some first := sites[0]? | throw "missing counted path index"
  let some (result,_) ← assignPathIndices p.format out visible sites first.field first.old
    (fun _ => true) p.fixed p.reads | throw "no common counted index"
  return result

/-- Re-elect each declared allocated section-symbol's owner-relative value. -/
def ownedSectionSymbols (src : ByteArray) : Except String (Array (Nat × Nat × Nat × Nat × Nat)) := do
  let v ← view src
  let f := v.format
  let mut out := #[]
  for (table,k) in v.sections.zipIdx do
    if table.kind != 2 && table.kind != 11 then continue
    need (table.file.len % f.symbol.size == 0) "partial owned symbol table"
    for i in [:table.file.len/f.symbol.size] do
      let sym := f.field src f.symbol (table.file.pos+i*f.symbol.size)
      if sym .link == 0 || sym .link ≥ 0xff00 || sym .info % 16 == 6 then continue
      let some owner := v.sections[sym .link]? | continue
      if f.field src f.sectionTable (v.shBase (sym .link)) .flags &&& 2 == 0 then continue
      let some displacement := SectionDisplacement.offset (sym .info % 16) owner.addr owner.file.len (sym .value) | continue
      out := out.push (k,i,sym .link,sym .info % 16,displacement)
  return out

/-- Source-zero gap realization of a shared fresh pool. The gap and common
source pool are resources of this placement, not properties of requested text. -/
def moveRawPool (src : ByteArray) (source : PathNameSource) (raw : ByteArray)
    (force : Bool) : Except String ByteArray := do
  let v := source.view
  let f := v.format
  let some base := source.linked[0]? | throw "fresh counted pool needs a linked owner"
  need (source.linked.all (fun r => r.pool == base.pool) &&
    source.worlds.all (fun (_,rs) => rs.all (fun r => r.pool == base.pool && r.phtOrigin == v.pht.pos)))
    "fresh counted pool requires common source bytes and PHT"
  need (![v.ehdr,v.pht].any (·.overlaps v.sht) && !v.ehdr.overlaps v.pht)
    "overlapping structural tables"
  let #[load] := (Array.range v.segments.size).filter (fun i =>
    (v.segments[i]?).any (·.kind == 1) && f.field src f.program (v.phBase i) .flags &&& 6 == 4) |
      throw "expected one read-only pool placement LOAD"
  let ph := f.field src f.program (v.phBase load)
  need (ph .fileSize == ph .memorySize) "fresh counted pool needs file-backed LOAD"
  let cut := ph .offset+ph .fileSize
  let alignment := source.linked.foldl (fun a r =>
    v.sections.foldl (fun a sec => if sec.kind == 6 && sec.file == r.extent then
      Nat.lcm a (max 1 (f.field src f.sectionTable (v.shBase sec.link) .alignment)) else a) a) 1
  let oldEnd := ph .address+ph .fileSize
  let pos := cut+(Layout.roundUp oldEnd alignment-oldEnd)
  let payload := base.pool ++ raw.push 0
  let area := Span.mk pos payload.size
  let gap := Span.mk cut (pos-cut+payload.size)
  let address := ph .address+pos-ph .offset
  need (address % alignment == 0 && address+payload.size ≤ 256^f.word)
    "fresh counted pool address alignment or exclusive end"
  need (gap.within src.size && v.exclusive gap &&
    ![v.ehdr,v.pht,v.sht].any (·.overlaps gap) && (gap.bytes src).data.all (· == 0))
    "fresh counted pool needs vacant source-zero gap"
  let mut fields := []
  for slot in [Slot.fileSize,.memorySize] do
    fields := (f.program.locate slot (v.phBase load),ph .fileSize+gap.len)::fields
  let mut moves : Array Move := #[]
  for sec in v.sections do
    if sec.kind == 6 then
      let some pool := v.sections[sec.link]? | throw "fresh pool owner missing"
      need (pool.kind == 3 && pool.file.bytes src == base.pool) "fresh pool owner differs"
      if !moves.any (fun m => m.index == sec.link) then
        moves := moves.push ⟨sec.link,pool,area,address,payload⟩
      for (slot,value) in [(Slot.offset,pos),(.address,address),(.fileSize,payload.size)] do
        fields := (f.sectionTable.locate slot (v.shBase sec.link),value)::fields
  let mut rows := []
  for r in source.linked do
    for (row,i) in r.rows.zipIdx do
      let span := Span.mk (r.extent.pos+i*f.dynamic.size) f.dynamic.size
      rows := span::rows
      if row.1 == 5 || row.1 == 10 then
        fields := (f.dynamic.locate .value span.pos,if row.1 == 5 then address else payload.size)::fields
  for (_,roles) in source.worlds do
    for r in roles do
      for (row,i) in r.rows.zipIdx do
        let span ← v.runtimeOrigin (some r.layers) src (r.extent.pos+i*f.dynamic.size) f.dynamic.size
        rows := span::rows
        if row.1 == 5 || row.1 == 10 then
          fields := (f.dynamic.locate .value span.pos,if row.1 == 5 then address else payload.size)::fields
  let mut symbolWords := []
  for table in v.sections do
    if table.kind == 2 || table.kind == 11 then
      need (table.file.len % f.symbol.size == 0) "partial owned symbol table"
      for i in [:table.file.len/f.symbol.size] do
        let base := table.file.pos+i*f.symbol.size
        let sym := f.field src f.symbol base
        if sym .link == 0 || sym .link ≥ 0xff00 || sym .info % 16 == 6 then continue
        let some move := moves.find? (fun m => m.index == sym .link) | continue
        if f.field src f.sectionTable (v.shBase move.index) .flags &&& 2 == 0 then continue
        let some displacement := SectionDisplacement.offset (sym .info % 16)
          move.old.addr move.old.file.len (sym .value) | continue
        let value := move.addr+displacement
        let cell := f.symbol.locate .value base
        need (value < 256^cell.len) "owned symbol value overflow"
        symbolWords := (cell,StoredNeeded.encode f cell.len value)::symbolWords
  let cells := fields.map Prod.fst
  let p ← prepare src source (if force then 15 else 29) true false cells (symbolWords.map Prod.fst)
  let mut words := (area,payload)::symbolWords
  for (cell,value) in fields do
    need (value < 256^cell.len) "fresh counted coordinate overflow"
    words := (cell,StoredNeeded.encode f cell.len value)::words
  let reads := p.reads ++ rows.flatMap (fun r => outsideFields r cells)
  let originalOwners ← ownedSectionSymbols src
  let out ← DynamicRows.write src words reads
  need (originalOwners == (← ownedSectionSymbols out)) "allocated section symbol meaning changed"
  let some fresh ← pathNameSource out | throw "missing fresh counted pool roles"
  let p ← prepare out fresh (if force then 15 else 29) true false (counted := some raw)
  let sites := p.sites.map fun site => {site with old := base.pool.size}
  let some first := sites[0]? | throw "missing appended counted index"
  let visible := raw.extract 0 (raw.data.findIdx (· == 0))
  let some (result,_) ← assignPathIndices p.format out visible sites first.field first.old
    (fun _ => true) p.fixed p.reads | throw "appended counted index unavailable"
  need (originalOwners == (← ownedSectionSymbols result)) "final allocated symbol meaning changed"
  return result

def retainsCounted (target : PathNameSource) (raw : ByteArray) : Bool :=
  target.linked.all fun role => role.rows.all fun (tag,index) =>
    !pathTag tag || role.pool.extract index (index+raw.size+1) == raw.push 0

/-- The counted storage contract concerns each elected section pool. Runtime
interpretation remains only the C-string prefix. -/
def checkRaw (src : ByteArray) (source : PathNameSource) (raw : ByteArray) (force : Bool)
    (out : ByteArray) : Except String ByteArray := do
  let visible := raw.extract 0 (raw.data.findIdx (· == 0))
  let out ← check src source visible force out true
  let some target ← pathNameSource out | throw "missing counted target"
  need (hasRequestRole source raw) "no acquired DYNAMIC for counted path"
  need (retainsCounted target raw)
    "section path does not retain full counted operand"
  return out


/-- Counted bytes after the first NUL are storage, not C-string meaning. The
ordinary full-payload realization is preferred; the bounded fallback keeps them. -/
def chooseRawSet (src : ByteArray) (source : Option PathNameSource) (raw : ByteArray)
    (force : Bool) (ordinary : Except String ByteArray)
    (preferred : ByteArray → Bool := fun _ => true) : Except String ByteArray :=
  if raw.data.contains 0 then do
    match source with
    | none => ordinary
    | some source => do
      need (hasRequestRole source raw) "no acquired DYNAMIC for counted path"
      if let .ok same := checkRaw src source raw force src then return same
      let checked := fun candidate => candidate >>= checkRaw src source raw force
      if let .ok out := checked ordinary then return out
      let text := raw.extract 0 (raw.data.findIdx (· == 0))
      if let .ok out := checked (stored src source (if force then 15 else 29) text true (some raw)) then
        return out
      let moved := fun _ : Unit => checked (moveRawPool src source raw force)
      if let .ok out := checked (rawSpelling src source raw force) then
        if !preferred out then
          if let .ok other := moved () then
            if preferred other then return other
        return out
      moved ()
  else chooseSet src source raw force ordinary

end Patchelf.Elf.ClassView.MappedPathSet
