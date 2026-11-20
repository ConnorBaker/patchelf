module

public import Patchelf.Elf.NeededReplacement
public import Patchelf.Elf.ClassCacheNotes

@[expose] public section
namespace Patchelf.Elf.NeededReplacement
open ClassView StoredNeeded

/-- Replacing a spelling uses its requested bytes and terminating zero. Every
    section symbol that reads that pool must still resolve its original name. -/
def spellingWindow (v : View) (src : ByteArray) (origins : List Nat)
    (field : Span) : Except String (List Span) := do
  let si ← uniqueIndex v.sections (fun s => s.kind == 3 && s.file.overlaps field) "spelling string table"
  let some owner := v.sections[si]? | throw "missing string table"
  need (si != v.names && owner.file.pos ≤ field.pos && field.pos+field.len ≤ owner.file.pos+owner.file.len &&
    field.within src.size && !v.ehdr.overlaps field && !v.sht.overlaps field && !v.pht.overlaps field &&
    origins.all (fun p => !(Span.mk p v.pht.len).overlaps field) && v.exclusive field owner)
    "dependency spelling overlaps another file owner"
  let before := owner.file.bytes src
  let mut reads := []
  for tab in v.sections.filter (·.link == si) do
    if tab.kind == 6 then continue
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
def spellingMaterials (src old text : ByteArray) : Except String (View × Words × List Span) := do
  let v ← view src
  let some layers := v.i386Pages src | throw "mapped spelling requires i386"
  need (!text.data.contains 0 && text.size ≤ old.size && !old.isEmpty) "requested name exceeds source spelling"
  let _ ← (noRuntimeCache src.size).run src
  let encoded := text.push 0
  let origins ← v.i386ProgramRoles src layers
  let reserved ← MappedVersym.phaseExclusions v src layers origins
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
  for origin in origins do
    let (active,addr,pool) ← v.mappedStringTable src layers origin
    need (active.any (·.1 == 0x6ffffff0)) "dependency spelling requires versioned symbol observations"
    need (active.all fun (t,_) => [1,2,3,4,5,6,7,8,9,10,11,14,15,17,18,19,20,21,23,29,30,35,36,37,
      0x6ffffef5,0x6ffffff0,0x6ffffff9,0x6ffffffa,0x6ffffffb,0x6ffffffe,0x6fffffff].contains t)
      "unsupported role in dependency spelling"
    for (tag,kind) in [(4,5),(0x6ffffef5,0x6ffffff6)] do
      for (_,ptr) in active.filter (·.1 == tag) do
        let h ← uniqueIndex v.sections (fun sec => sec.kind == kind && sec.addr == ptr) "runtime hash table"
        let some hash := v.sections[h]? | throw "missing runtime hash table"
        let window ← v.runtimeOrigin (some layers) src ptr hash.file.len
        let data := window.bytes src
        let word := fun i => v.format.read data (4*i) 4
        if tag == 4 then
          need (data.size == 4*(2 + word 0 + word 1)) "invalid SysV hash extent"
        else
          let firstBucket := 4 + word 2
          need (data.size ≥ firstBucket*4 + word 0*4 && word 0 > 0 &&
            (data.extract (firstBucket*4) ((firstBucket+word 0)*4)).data.all (· == 0))
            "dependency spelling requires empty GNU hash buckets"
        protectedFiles := window :: protectedFiles
    let req ← MappedRequirements.atRole v src layers origin
    let providers := req.filterMap fun e => if e.provider == old then some (v.format.read src e.site.word.pos 4) else none
    for i in locations active pool ++ providers do
      let va := addr+i
      let area : Span := ⟨va,encoded.size⟩
      need (reserved.all fun span => !area.overlaps span) "dependency spelling reaches mutable runtime storage"
      let w ← v.runtimeOrigin (some layers) src va encoded.size
      writes := (w,encoded)::writes
  need (!writes.isEmpty) "no active source spelling"
  let mut reads ← declaredObjects v src
  for (span,_) in writes do
    reads := (← spellingWindow v src origins span) ++ reads
    need (!(protectedFiles.any (·.overlaps span))) "dependency spelling changes executable or hash storage"
    for layer in layers do
      if (Span.mk layer.fileBase layer.fileVA.len).overlaps span then
        need (span.pos ≥ layer.fileBase &&
          reserved.all (fun r => !(Span.mk (layer.fileVA.pos+span.pos-layer.fileBase) span.len).overlaps r))
          "dependency spelling aliases reserved runtime storage"
  return (v,writes,reads)

def spellNeeded (src old text : ByteArray) : Except String ByteArray := do
  let (v,writes,reads) ← spellingMaterials src old text
  let out ← spellBytes src writes reads
  let (names,aux) ← interpret src
  checkObservation true (names.map (action [(old,text)]),aux) out
  let linked ← v.dynamicStrings src
  need ((← v.dynamicStrings out) == replacedStrings linked 1 (some old) text) "linked dependency spelling differs"
  checkForeignNames src out [(old,text)]
  retainForeignOperands src out
  let notes ← roleNotes src
  need (roleNotesCacheFree notes) "cached dependencies require a cache policy"
  (NoteFrame.byUse notes).check out
  return out

/-- Existing indexed realizations retain priority; spelling is independently
    interpreted on the original source, including after an indexed conflict. -/
def foreignReplaceWithSpelling (src : ByteArray) (pairs : List Names) (page : Nat) : Except String ByteArray := do
  match foreignReplace src pairs page with
  | .ok out => return out
  | .error previous =>
    let spelling : Except String ByteArray := do
      let v ← view src
      unless v.linuxI386 src do throw previous
      let (owners,versions) ← StoredNeeded.interpret src
      let versioned := (← MappedRequirements.roles v src).flatMap (List.map MappedRequirements.Entry.provider)
      let linked := owners.flatMap fun (entry : StoredNeeded.Value) => [entry.2.1,entry.2.2]
      let active := effectivePairs pairs ((← originalNeededNames v src) ++ linked ++ versioned)
      let [(old,text)] := active | throw previous
      let out ← spellNeeded src old text
      checkObservation true (owners.map (StoredNeeded.action pairs),versions) out
      checkForeignNames src out pairs
      return out
    match spelling with
    | .ok out => return out
    | .error _ => throw previous

end Patchelf.Elf.NeededReplacement
