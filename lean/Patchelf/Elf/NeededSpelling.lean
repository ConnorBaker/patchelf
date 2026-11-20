module

public import Patchelf.Elf.NeededReplacement
public import Patchelf.Elf.ClassCacheNotes
public import Patchelf.Elf.ClassPathSlot
public import Patchelf.Elf.VersionDefinitions

@[expose] public section
namespace Patchelf.Elf.NeededReplacement
open ClassView StoredNeeded

/-- Replacing a spelling uses its requested bytes and terminating zero. Every
    section symbol that reads that pool must still resolve its original name. -/
def spellingWindow (v : View) (src : ByteArray) (origins : List Nat)
    (field : Span) (definitions : Option DefinitionArea := none) : Except String (List Span) := do
  let si ← uniqueIndex v.sections (fun s => s.kind == 3 && s.file.overlaps field) "spelling string table"
  let some owner := v.sections[si]? | throw "missing string table"
  need (si != v.names && owner.file.pos ≤ field.pos && field.pos+field.len ≤ owner.file.pos+owner.file.len &&
    field.within src.size && !v.ehdr.overlaps field && !v.sht.overlaps field && !v.pht.overlaps field &&
    origins.all (fun p => !(Span.mk p v.pht.len).overlaps field) && v.exclusive field owner)
    "dependency spelling overlaps another file owner"
  let before := owner.file.bytes src
  let mut reads := []
  for (tab, i) in v.sections.zipIdx do
    if tab.link != si || tab.kind == 6 || definitions.any (·.index == i) then continue
    need ((tab.kind == 2 || tab.kind == 11) && tab.file.within src.size &&
      tab.file.len % v.format.symbol.size == 0) "unsupported linked spelling consumer"
    for j in [:tab.file.len/v.format.symbol.size] do
      let i := v.format.field src v.format.symbol (tab.file.pos+j*v.format.symbol.size) .name
      let some name := (StringTable.mk before).lookup i | throw "invalid linked symbol name"
      reads := ⟨owner.file.pos+i,name.size+1⟩ :: reads
  return reads

/-- The old file supplies every protected byte, including a live string's
    terminating zero. One combined licence handles aliases between occurrences. -/
def spellBytes (src : ByteArray) (writes : Words) (reads : List Span) : Except String ByteArray :=
  if Licensed src writes reads then .ok (emit src writes) else .error "dependency spelling conflicts with a live file read"

theorem spellBytes_useful {src : ByteArray} {writes : Words} {reads : List Span} (h : Licensed src writes reads) :
    spellBytes src writes reads = .ok (emit src writes) ∧
      (∀ (s : Span), s ∈ reads → s.bytes (emit src writes) = s.bytes src) ∧
      (∀ (w : Span × ByteArray), w ∈ writes → w.1.bytes (emit src writes) = w.2) := by
  exact ⟨by simp [spellBytes,h],fun _ member => emit_read h member,
    fun (_,_) member => emit_word h member⟩

/-- ELF file inspection of a defined, sized STT_OBJECT uses its symbol value
    within its allocated, file-backed section. Aliases contribute their own
    intervals even when their symbol names come from an unrelated string pool. -/
def declaredObjects (v : View) (src : ByteArray) : Except String (List Span) := do
  let f := v.format
  let mut reads := []
  for (tab,i) in v.sections.zipIdx do
    if tab.kind != 2 && tab.kind != 11 then continue
    need (tab.file.within src.size && tab.file.len%f.symbol.size == 0 &&
      f.field src f.sectionTable (v.shBase i) .entrySize == f.symbol.size)
      "invalid symbol table in dependency spelling"
    for j in [:tab.file.len/f.symbol.size] do
      let sym := f.field src f.symbol (tab.file.pos+j*f.symbol.size)
      let len := sym .fileSize
      let index := sym .link
      if sym .info % 16 != 1 || len == 0 || index == 0 then continue
      need (index != 0xffff) "extended symbol index requires an additional section binding"
      if index ≥ 0xff00 then continue
      let some owner := v.sections[index]? | throw "invalid object section index"
      if owner.kind == 8 || f.field src f.sectionTable (v.shBase index) .flags &&& 2 == 0 then continue
      let addr := sym .value
      need (owner.file.within src.size && owner.addr ≤ addr && addr+len ≤ owner.addr+owner.file.len)
        "object extends beyond its declared section"
      reads := ⟨owner.file.pos+(addr-owner.addr),len⟩ :: reads
  return reads

/-- Elect original roles and storage. Both write demands and retained first-NUL
    intervals can be decided before any destination exists. -/
def spellingMaterials (src old text : ByteArray) (source : MappedRequirements.Source) : Except String (Words × List Span) := do
  let v := source.view
  let layers := source.layers
  need (!text.data.contains 0 && text.size ≤ old.size && !old.isEmpty) "requested name exceeds source spelling"
  let encoded := text.push 0
  let origins := source.roles.map (·.origin)
  let reserved ← MappedVersym.phaseExclusions v src layers (source.roles.map (·.dynamic))
  let dyn ← v.section src ".dynamic"
  let some st := v.sections[dyn.link]? | throw "missing linked string table"
  need (dyn.kind == 6 && st.kind == 3 && v.sections.countP (·.kind == 6) == 1) "ambiguous linked DYNAMIC"
  let rows ← v.format.rows src dyn.file
  let locations := fun (rs : Array (Nat × Nat)) (pool : ByteArray) =>
    rs.toList.filterMap fun (tag,i) => if tag == 1 && (StringTable.mk pool).lookup i == some old then some i else none
  let nominal := locations rows (st.file.bytes src)
  let mut writes : Words := nominal.map fun i => (⟨st.file.pos+i,encoded.size⟩,encoded)
  let mut protectedFiles : List Span := []
  for j in [:v.segments.size] do
    let p := v.format.field src v.format.program (v.phBase j)
    if p .kind == 1 && p .flags &&& 1 != 0 then
      let page := loadPages 4096 p
      protectedFiles := ⟨page.fileBase,page.fileVA.len⟩ :: protectedFiles
  let definitions ← if v.sections.any (·.kind == 0x6ffffffd) then
    some <$> v.linkedDefinitionArea src
  else pure none
  let mut reads ← declaredObjects v src
  let mut objects : List Span := []
  if let some area := definitions then
    let observed ← area.denote v.format src
    reads := area.table :: reads
    for (off, name) in observed.names do
      reads := ⟨area.strings.pos+off, name.size+1⟩ :: reads
  for role in source.roles do
    let active := role.dynamic.2
    let (addr,pool) := role.pool
    let live := role.symbols
    objects := live.objects.toList.map Prod.fst ++ objects
    if !live.symbols.isEmpty then
      let sym ← versionDefinitionTagValue active 6
      reads := (← v.runtimeOrigin (some layers) src sym live.symbols.size) :: reads
      for i in [:live.names.size] do
        let off := v.format.field live.symbols v.format.symbol (i*v.format.symbol.size) .name
        let len := (live.names[i]?.join.map ByteArray.size).getD 0 + 1
        reads := (← v.runtimeOrigin (some layers) src (addr+off) len) :: reads
    need (active.all fun (t,_) => [1,2,3,4,5,6,7,8,9,10,11,14,15,17,18,19,20,21,23,24,29,30,35,36,37,
      0x6ffffef5,0x6ffffff0,0x6ffffff9,0x6ffffffa,0x6ffffffb,0x6ffffffe,0x6fffffff].contains t || (verdefTag t && definitions.isSome))
      "unsupported role in dependency spelling"
    if active.any (fun (t,_) => verdefTag t) then
      let some area := definitions | throw "missing linked version definitions"
      let ptr ← versionDefinitionTagValue active 0x6ffffffc
      need ((← versionDefinitionTagValue active 0x6ffffffd) == area.count &&
        (← v.runtimeOrigin (some layers) src ptr area.table.len) == area.table &&
        (← v.runtimeOrigin (some layers) src addr pool.size) == area.strings)
        "version-definition spelling origins differ"
    let providers := role.requirements.filterMap fun e => if e.provider == old then some (v.format.read src e.site.word.pos 4) else none
    for i in locations active pool ++ providers do
      let va := addr+i
      let area : Span := ⟨va,encoded.size⟩
      need (reserved.all fun span => !area.overlaps span) "dependency spelling reaches mutable runtime storage"
      let w ← v.runtimeOrigin (some layers) src va encoded.size
      writes := (w,encoded)::writes
  need (!writes.isEmpty) "no active source spelling"
  for (span,_) in writes do
    reads := (← spellingWindow v src origins span definitions) ++ reads
    need (!(protectedFiles.any (·.overlaps span))) "dependency spelling changes executable storage"
    for layer in layers do
      if (Span.mk layer.fileBase layer.fileVA.len).overlaps span then
        need (span.pos ≥ layer.fileBase &&
          reserved.all (fun r => !(Span.mk (layer.fileVA.pos+span.pos-layer.fileBase) span.len).overlaps r))
          "dependency spelling aliases reserved runtime storage"
        for j in [:span.len] do
          let off := span.pos+j
          let va := layer.fileVA.pos+off-layer.fileBase
          if objects.any (fun r => r.pos ≤ va && va < r.pos+r.len) then
            if (← initialOffset layers src.size va) == some off then reads := ⟨off,1⟩ :: reads
  return (writes,reads)

/-- Interpret each original dependency before solving for shared physical index words. -/
def neededFields (f : Format) (base : Nat) (rows : Array (Nat × Nat)) (pool : StringTable)
    (physical : Span → Except String Span) (pairs : List Names) : Except String (Array (PathIndex × ByteArray)) := do
  let mut choices := #[]
  for ((tag,old),i) in rows.zipIdx do
    if tag == 1 then
      let some name := pool.lookup old | throw "invalid dependency index"
      let field ← physical (f.dynamic.locate .value (base+i*f.dynamic.size))
      choices := choices.push (⟨field,pool,old⟩,StoredNeeded.rename pairs name)
  return choices

structure OccurrenceMaterials where
  format : Format
  sites : Array PathIndex
  goals : Array ByteArray
  allowed : PathIndex → Bool
  frame : List Span

def occurrenceMaterials (src : ByteArray) (pairs : List Names) (source : MappedRequirements.Source) : Except String OccurrenceMaterials := do
  let v := source.view
  let layers := source.layers
  let origins := source.roles.map (·.origin)
  let (_,notes) ← (noRuntimeCache src.size).run src
  let (((_,canonical),extent),_) ← (StoredNeeded.select src.size).run src
  let dyn ← v.section src ".dynamic"
  let pool ← v.section src ".dynstr"
  need (dyn.kind == 6 && pool.kind == 3 && v.sections[dyn.link]? == some pool)
    "inconsistent dependency pool"
  let linked ← neededFields v.format dyn.file.pos (← v.format.rows src dyn.file)
    ⟨pool.file.bytes src⟩ pure pairs
  let mut all := linked
  for site in canonical do
    let old := index v.format (site.word.bytes src)
    for strings in [site.runtime,site.linked] do
      let some name := strings.lookup old | throw "invalid source dependency index"
      all := all.push (⟨site.word,strings,old⟩,StoredNeeded.rename pairs name)
  for role in source.roles do
    let (base,rows) := role.dynamic
    let bytes := role.pool.2
    let mapped ← neededFields v.format base rows ⟨bytes⟩
      (fun span => v.runtimeOrigin (some layers) src span.pos span.len) pairs
    all := all ++ mapped
    for entry in role.requirements do
      let site := entry.site
      let old := index v.format (site.word.bytes src)
      all := all.push (⟨site.word,site.runtime,old⟩,StoredNeeded.rename pairs entry.provider)
  let (sites,goals) := all.unzip
  let allowed := fun (site : PathIndex) => Id.run do
    if v.dynamicFieldAllowed dyn origins (linked.any (fun x => x.1.field == site.field)) site.field then return true
    let some body := extent | return false
    let some owner := v.sections.find? (fun s => s.kind == 0x6ffffffe && s.file == body) | return false
    return canonical.any (fun s => s.version && s.word == site.field) &&
      v.exclusive site.field (some owner) && ![v.ehdr,v.sht,v.pht].any (·.overlaps site.field) &&
      origins.all (fun p => !site.field.overlaps ⟨p,v.pht.len⟩)
  let (_,operands) ← observeRelocationSites src fun _ _ _ reads => reads
  let frame := (operands.flatten.flatten.filterMap id).toList.map (fun n => (⟨n,1⟩ : Span))
  return ⟨v.format,sites,goals,allowed,notes ++ frame ++ (← declaredObjects v src)⟩

def occurrencePlan (src : ByteArray) (pairs : List Names) (source : MappedRequirements.Source) : Except String Words := do
  let m ← occurrenceMaterials src pairs source
  let some (_,words) ← planPathIndices m.format src .empty m.sites m.allowed [] m.frame m.goals |
    throw "no common stored dependency index"
  return words

theorem occurrencePlan_useful (hm : occurrenceMaterials src pairs source = .ok m)
    (h : PathIndex.Resources m.format src .empty m.sites m.allowed picked [] m.frame m.goals) :
    occurrencePlan src pairs source = .ok (PathIndex.words m.format picked) := by
  simp [occurrencePlan,hm,planPathIndices_useful h,Bind.bind,Except.bind,Pure.pure,Except.pure]

def replaceStoredOccurrences (src : ByteArray) (pairs : List Names) (source : MappedRequirements.Source)
    (original : Observation) : Except String ByteArray := do
  let out := emit src (← occurrencePlan src pairs source)
  let (owners,versions) := original
  checkObservation true (owners.map (action pairs),versions) out
  let result ← finishWith src out (some source) pairs
  retainForeignOperands src result
  return result

/-- Reuse the same linked and runtime observations for the last spelling alternative. -/
def foreignReplaceWithSpelling (src : ByteArray) (pairs : List Names) (page : Nat) : Except String ByteArray :=
  foreignWith src pairs page fun source (owners,versions) => do
    if let .ok out := replaceStoredOccurrences src pairs source (owners,versions) then return out
    let versioned := source.roles.flatMap (fun r => r.requirements.map (·.provider))
    let linked := owners.flatMap fun e => [e.2.1,e.2.2]
    let [(old,text)] := effectivePairs pairs (source.dependencies ++ linked ++ versioned) |
      throw "no single dependency spelling"
    let (writes,reads) ← spellingMaterials src old text source
    let out ← spellBytes src writes reads
    checkObservation true (owners.map (action pairs),versions) out
    MappedRequirements.checkElected (some source) out pairs
    retainForeignOperands src out
    need (roleNotesCacheFree (← roleNotes src)) "cached dependencies require a cache policy"
    return out

end Patchelf.Elf.NeededReplacement
