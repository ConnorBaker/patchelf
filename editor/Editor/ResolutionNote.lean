import Editor.Dynamic
import Editor.ResolutionErase
import Editor.ResolutionRegister

namespace Editor.ResolutionNote

open Header (Area Entry Format Writes emit)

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
  let ws ← registration src staged.size st ss.size names ph (stored.map (·.val)) pos va prior.size record.size
  unless Header.preserves staged (Header.fileReaders after support.ranges ++ spans) ws do throw "cache metadata has another reader"
  let out := emit staged ws
  let (_,finalPs) ← Section.rows out true
  let some published := finalPs.find? (·.base == ph.base) | throw "missing emitted PT_NOTE"
  unless (← mappedNotes out finalPs published).all (· == payload) do throw "emitted NOTE payload differs"
  return out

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

def drop (src : ByteArray) : E ByteArray :=
  Prod.fst <$> eraseWith (fun ps ss _ => Prod.snd <$> storage src ps ss) src

end Editor.ResolutionNote
