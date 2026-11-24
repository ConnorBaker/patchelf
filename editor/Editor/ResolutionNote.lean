import Editor.Dynamic
import Editor.ResolutionView

namespace Editor.ResolutionNote

open Header (Area Entry Format Writes emit)
private def zeros (n : Nat) : ByteArray := ⟨Array.replicate n 0⟩

def encode (f : Format) (desc : ByteArray) : ByteArray :=
  f.encode owner.size 4 ++ f.encode desc.size 4 ++ f.encode noteType 4 ++
  owner ++ zeros (aligned owner.size 4-owner.size) ++ desc ++ zeros (aligned desc.size 4-desc.size)

private def storage (src : ByteArray) (ps ss : Array Entry) : E (Dynamic.MemorySupport × List Area) := do
  let some m := Dynamic.memorySupport src ps ss | throw "uninspected resolution-note memory readers"
  return (m,Header.fileReaders ps m.ranges)

/-- The active original NOTE sequence followed by the cache is one ordinary
    mapped payload. Section indices retain their meaning when the SHT grows. -/
private def insert (src desc : ByteArray) (pageSize : Option Nat) : E ByteArray := do
  unless validDescriptor desc do throw "invalid resolution cache descriptor terminators"
  let f := Header.format src
  let ((pt,ps),(st,ss)) ← Header.readDirectory src
  let names ← Section.stringTable src ss
  let complete := fun (p : Entry) a => covered ps p && p.extent == p.file.len &&
    (scan f (p.file.bytes src) a).2 == p.file.len
  let note := ps.find? fun p => p.kind == 4 && p.alignment ≤ 4 && complete p 4
  let separate := note.isNone && ps.any (·.kind == 4)
  if separate && !(ps.all fun p => p.kind != 4 || complete p p.alignment) then throw "no extensible PT_NOTE"
  let retained ← note.mapM fun p => do
    let b := p.file.bytes src
    unless (← mappedNotes src ps p).all (· == b) do throw "shadowed retained NOTE contents"
    return b
  let prior := retained.getD ByteArray.empty
  let existing := names.file.bytes src
  let stored := if names.va == 0 then none else StringPool.stored existing sectionName
  let reuse := stored.isSome
  unless (← f.read src (names.base+8) f.width) &&& 2 == 0 && ss.size+1 < 0xff00 && (names.va == 0 || reuse) && desc.size < 2^32 do throw "unsupported cache section directory"
  let (support,observed) ← storage src ps ss
  let spans := observed ++ (ss.toList.filter (·.kind != 8)).map (·.file) ++
    (ps.toList.filter (fun p => p.kind != 1 && p.kind != 6)).map (·.file)
  let record := encode f desc
  let payload := prior ++ record
  let metadata := [Area.mk 0 f.headerSize,pt,st]
  let placed ← Dynamic.freshPlace src payload ps ss metadata support spans 4 pageSize (if note.isNone then some 4 else none)
  let (pos,va,plan) ← if Header.preserves src spans placed.2.2 then pure placed else do
    let some alternative := note.bind (fun carrier => ps.findSome? (fun load => do
      let t ← Header.readableTail? src ps ss metadata carrier load payload.size false
      let ws := (t.pos,payload) :: t.writes
      guard (t.pos%4 == 0 && t.va%4 == 0 && support.ranges.all (!t.memory.overlaps ·) && Header.preserves src spans ws)
      return (t.pos,t.va,ws))) | throw "note placement changes observed storage"
    pure alternative
  let staged := emit src plan
  let (_,after) ← Section.rows staged true
  let some ph := if separate then after.back?.filter (·.kind == 4) else
      after.find? (fun p => p.kind == 4 && note.all (fun n => p.file == n.file && p.va == n.va))
    | throw "lost original PT_NOTE"
  let field := f.putWord ph.base
  let pg := [field (f.rowOffset true) pos,field (f.rowAddress true) va,field f.physical va,
    field (f.rowSize true) payload.size,field f.memorySize payload.size,field (f.rowAlignment true) 4]
  let nameBytes := if reuse then ByteArray.empty else existing ++ sectionName.push 0
  let tablePos := aligned (staged.size+nameBytes.size) f.width
  let namesBase := names.base-st.pos
  let table := if reuse then st.bytes src else emit (st.bytes src) [f.putWord namesBase (f.rowOffset false) staged.size,
    f.putWord namesBase (f.rowSize false) nameBytes.size]
  let row := emit (zeros (f.stride false)) [(0,f.encode (stored.map (·.val) |>.getD existing.size) 4),(4,f.encode 7 4),
    f.putWord 0 8 2,f.putWord 0 (f.rowOffset false) (pos+prior.size),
    f.putWord 0 (f.rowAddress false) (va+prior.size),f.putWord 0 (f.rowSize false) record.size,
    f.putWord 0 (f.rowAlignment false) 4]
  unless tablePos+table.size+row.size < f.limit do throw "cache directories exceed address width"
  let ws := pg ++ [f.putWord 0 (f.pick 32 40) tablePos,(f.pick 48 60,f.encode (ss.size+1) 2),
    (staged.size,nameBytes ++ zeros (tablePos-staged.size-nameBytes.size) ++ table ++ row)]
  unless Header.preserves staged (Header.fileReaders after support.ranges ++ spans) ws do throw "cache metadata has another reader"
  let out := emit staged ws
  let (_,finalPs) ← Section.rows out true
  let some published := finalPs.find? (·.base == ph.base) | throw "missing emitted PT_NOTE"
  unless (← mappedNotes out finalPs published).all (· == payload) do throw "emitted NOTE payload differs"
  return out

def stale := "--build-resolution-cache: a resolution cache note is already present; rebuild from an unpatched binary"

private def checked (src desc : ByteArray) (pageSize : Option Nat) :
    E {out // inspect out = .ok ⟨some (some desc),[desc]⟩} := do
  let ⟨original,hs⟩ ← Dynamic.witness (inspect src)
  if h : original = ⟨some (some desc),[desc]⟩ then return ⟨src,h ▸ hs⟩
  unless original == ⟨none,[]⟩ do throw stale
  let out ← insert src desc pageSize
  let ⟨current,ho⟩ ← Dynamic.witness (inspect out)
  if h : current = ⟨some (some desc),[desc]⟩ then return ⟨out,h ▸ ho⟩
  else throw "inconsistent emitted resolution note"

def publish (src descriptor : ByteArray) (pageSize : Option Nat := none) : E ByteArray :=
  Subtype.val <$> checked src descriptor pageSize

theorem publish_reads {src desc out pageSize} (h : publish src desc pageSize = .ok out) :
    inspect out = .ok ⟨some (some desc),[desc]⟩ :=
  Dynamic.checkedProperty (checked src desc pageSize) h

theorem publish_same {src descriptor : ByteArray} (pageSize : Option Nat)
    (h : inspect src = .ok ⟨some (some descriptor),[descriptor]⟩) :
    publish src descriptor pageSize = .ok src := by
  simp only [publish,checked,Dynamic.witness_ok h,bind,Except.bind,↓reduceDIte,pure,Except.pure]
  rfl

/-- Consumers of a section index include link fields, relocation targets, symbol
    definitions and the member indices of SHT_GROUP/SHT_SYMTAB_SHNDX. -/
private def unreferenced (f : Format) (src : ByteArray) (ss : Array Entry) (index : Nat) : E Bool := do
  if (← f.read src (f.pick 50 62) 2) == index then return false
  for r in ss do
    if (← f.read src (r.base+f.pick 24 40) 4) == index then return false
    let flags ← f.read src (r.base+8) f.width
    if ([4,9].contains r.kind || flags &&& 0x40 != 0) && (← f.read src (r.base+f.pick 28 44) 4) == index then return false
    if [2,11,17,18].contains r.kind then
      let sym := r.kind == 2 || r.kind == 11
      let n := if sym then f.pick 16 24 else 4
      unless r.file.len%n == 0 && (← f.read src (r.base+f.pick 36 56) f.width) == n do return false
      for j in [(if r.kind == 17 then 1 else 0):r.file.len/n] do
        let k := r.file.pos+j*n
        if (← f.read src (if sym then k+f.pick 14 6 else k) (if sym then 2 else 4)) == index then return false
  return true

/-- Keep the original section ordinals. The last cache section can be removed
    outright; a cache in the middle leaves a null section at that ordinal. -/
def drop (src : ByteArray) : E ByteArray := do
  let some s ← Section.named? src sectionName | do
    unless (← inspect src).runtime.isEmpty do throw "unnamed runtime resolution note"
    return src
  let f := Header.format src
  let ((pt,ps),(st,ss)) ← Header.readDirectory src
  unless [Area.mk 0 f.headerSize,pt,st].all (!s.file.overlaps ·) &&
    (← unreferenced f src ss ((s.base-st.pos)/f.stride false)) do throw "cache section has another owner"
  let (_,obs) ← storage src ps ss
  let mut ws : Writes := [(s.file.pos,zeros s.file.len),(s.base,zeros (f.stride false))]
  if s.base+f.stride false == st.stop then ws := (f.pick 48 60,f.encode (ss.size-1) 2) :: ws
  let foreign := (ss.toList.filter (fun t => t.kind != 8 && t.base != s.base)).map (·.file)
  for p in ps do
    if !p.file.overlaps s.file then continue
    if p.kind == 1 then continue
    unless p.kind == 4 && p.file.covers s.file && p.file.stop == s.file.stop && p.file.len == p.extent do
      throw "cache shares another program payload"
    let n := s.file.pos-p.file.pos
    let bytes := s.file.bytes src
    let some d := (scan f bytes 4).1.head? | throw "cache would truncate a foreign note"
    unless encode f d == bytes && (← mappedNotes src ps p).all (fun b =>
      b.extract n b.size == bytes && (scan f (b.extract 0 n) p.alignment).2 == n) do
      throw "cache would truncate a foreign note"
    ws := (if n == 0 then [(p.base,zeros (f.stride true))] else
      [f.putWord p.base (f.rowSize true) n,f.putWord p.base f.memorySize n]) ++ ws
  unless Header.preserves src (obs++foreign) ws do throw "cache storage has another reader"
  let out := emit src ws
  unless (← inspect out) == ⟨none,[]⟩ do throw "resolution note survives invalidation"
  return out

end Editor.ResolutionNote
