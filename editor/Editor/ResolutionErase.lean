import Editor.Versions
import Editor.Frame
import Editor.LoadMapping
import Editor.Window
import Editor.ResolutionView

namespace Editor.ResolutionNote
open Header (Area Entry Format Writes emit)

private def zeros (n : Nat) : ByteArray := ⟨Array.replicate n 0⟩

def encode (f : Format) (desc : ByteArray) : ByteArray :=
  f.encode owner.size 4 ++ f.encode desc.size 4 ++ f.encode noteType 4 ++
  owner ++ zeros (aligned owner.size 4-owner.size) ++ desc ++ zeros (aligned desc.size 4-desc.size)

private def retainFile (src : ByteArray) (reclaimed : List Area) (areas : List Area) (ws : Writes) : Writes :=
  ws.map fun (pos,raw) =>
    if !reclaimed.contains ⟨pos,raw.size⟩ then (pos,raw) else
    let kept := areas.foldl (init := raw) fun bytes a =>
      let ⟨lo,hi⟩ := Std.Rco.HasRcoIntersection.intersection (pos...pos+raw.size) (a.pos...a.stop)
      if lo < hi then src.copySlice lo bytes (lo-pos) (hi-lo) else bytes
    (pos,kept)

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
def erasure (storage : Array Entry → Array Entry → List Area → E (List Area)) (src : ByteArray) (retain := false) : E (Writes × List Area) := do
  let some s ← Section.named? src sectionName | do
    unless (← inspect src).runtime.isEmpty do throw "unnamed runtime resolution note"
    return ([],[])
  let f := Header.format src
  let ((pt,ps),(st,ss)) ← Header.readDirectory src
  unless [Area.mk 0 f.headerSize,pt,st].all (!s.file.overlaps ·) &&
    (← unreferenced f src ss ((s.base-st.pos)/f.stride false)) do throw "cache section has another owner"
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
  let obs ← storage ps ss (ws.map fun (pos,raw) => ⟨pos,raw.size⟩)
  let last := s.base+f.stride false == st.stop
  let reclaimed := s.file :: (if last then [⟨s.base,f.stride false⟩] else [])
  let final := if retain then retainFile src reclaimed (obs++foreign) ws else ws
  unless Header.preserves src (obs++foreign) final do throw "cache storage has another reader"
  return (final,obs)

def eraseWith (storage : Array Entry → Array Entry → List Area → E (List Area)) (src : ByteArray) :
    E (ByteArray × List Area) := do
  let (ws,obs) ← erasure storage src
  let out := emit src ws
  unless (← inspect out) == ⟨none,[]⟩ do throw "resolution note survives invalidation"
  return (out,obs)

/-- Preserve the original selectors and operands of the ordered LOAD mapping
    where an unneeded section-header slot shares their physical backing. -/
def loadLoans (f : Format) (ps : Array Entry) : List Area :=
  [⟨4,2⟩,⟨f.pick 28 32,f.width⟩,⟨f.pick 42 54,4⟩] ++ ps.toList.flatMap fun p =>
    if p.kind != 1 then [] else
    [⟨p.base,4⟩,⟨p.base+f.programFlags,4⟩] ++
    [f.rowOffset true,f.rowAddress true,f.rowSize true,f.memorySize].map fun i => ⟨p.base+i,f.width⟩

def paysLoads (b : OccurrenceErase.Bindings) (v : Header.View) :=
  (Section.rows v true).toOption.any fun (_,ps) => ElfTheory.LoadMapping.agrees b.programTable.2 ps

def pathLoans (src : ByteArray) (b : OccurrenceErase.Bindings)
    (storage : Array Entry → Array Entry → List Area → E (List Area)) (ps ss : Array Entry) (sites : List Area) := do
  return loadLoans (Header.format src) ps ++ b.foreignAreas ++ (← Versions.runtimeAreas src ps ss) ++ (← storage ps ss sites)

/-- Elect from the source, pay the final bytes shared by independent readers,
    and retain the chosen schedule only when its wire interpretation is the residual. -/
def prefixErasure (storage : Array Entry → Array Entry → List Area → E (List Area)) (src : ByteArray) := do
  let some b := OccurrenceErase.observe? src | throw "unavailable original cache occurrence"
  let result ← erasure (pathLoans src b storage) src true
  let view := Header.View.schedule src result.1
  unless paysLoads b view do throw "original LOAD mapping changes"
  unless state view = OccurrenceErase.residual b.meaning do throw "independent note reading changed"
  return result

def pathErase (storage : Array Entry → Array Entry → List Area → E (List Area)) (src : ByteArray) := do
  unless ← Dynamic.pathsAbsent src do throw "a directory still has a search path"
  return emit src (← prefixErasure storage src).1

/-- Interpret the prescribed directory widths on the original NOTE payload.
    Each read at those widths must then be funded by the physical byte schedule. -/
def prefixGrant (src : ByteArray) (b : OccurrenceErase.Bindings) (writes : Writes) : Bool :=
  let dirs := writes.filter fun (pos,raw) => pos != b.named.file.pos || raw.size != b.named.file.len
  let view := Header.View.schedule src dirs
  let q := noteState src.size
  let ws := Header.View.schedule src writes
  decide (q.run view = OccurrenceErase.residual b.meaning) && (q.spans view).all fun a => decide (ws.area a = view.area a)

theorem prefixGrant_sound (ok : prefixGrant src b ws) (room : ∀ w ∈ ws, w.1+w.2.size ≤ src.size) :
    state (Header.View.schedule src ws) = OccurrenceErase.residual b.meaning := by
  simp only [prefixGrant,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,Header.View.schedule_eq,Header.View.area_source] at ok
  simpa only [state,Header.View.schedule_eq,Header.View.source_size,OldStorage.emit_bounded_size src ws room]
    using ((noteState src.size).locality _ _ ok.2).trans ok.1

/-- A qualified write schedule publishes that file, its freshly elected NOTE
    residual, and any original query on the funded intervals. -/
theorem pathErase_from {q : Acquisition.Query α}
    (absent : Dynamic.pathsAbsent src = .ok true) (original : OccurrenceErase.observe? src = some b)
    (funded : erasure (pathLoans src b storage) src true = .ok (writes,held))
    (room : ∀ w ∈ writes, w.1+w.2.size ≤ src.size) (grant : prefixGrant src b writes)
    (mapping : paysLoads b (Header.View.schedule src writes))
    (paid : Header.preserves src held writes) (bounded : ∀ a ∈ held, a.stop ≤ src.size)
    (enrolled : ∀ a ∈ q.spans src, a ∈ held) :
    pathErase storage src = .ok (emit src writes) ∧ OccurrenceErase.remaining src = some (state (emit src writes)) ∧
    q.run (emit src writes) = q.run src := by
  have notes := prefixGrant_sound grant room
  rw [Header.View.schedule_eq] at notes mapping
  refine ⟨?_,by simp [OccurrenceErase.remaining,OccurrenceErase.interpret,original,notes],q.locality _ _ fun a m => ?_⟩
  · simp [pathErase,prefixErasure,absent,bind,Except.bind,original,funded,Header.View.schedule_eq,mapping,notes]; rfl
  · exact OldStorage.emit_keeps src writes held a paid (enrolled a m) (bounded _ (enrolled a m))

end Editor.ResolutionNote
