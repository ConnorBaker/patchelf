import Dropped
import Marker
open Editor Editor.Header ResolutionNote Wheel FileReading CachedSource
open private zeros unreferenced storage from Editor.ResolutionNote
open private irrelevant from Dropped
namespace CachedSource
/-- Three original coordinates determine the file, its intact section-name pool, both directories and linked/named path readings. -/
structure Removed (src : ByteArray) where
  ws : Writes
  originalSections : Array Entry
  originalPrograms : Array Entry
  program : Entry
  cacheSection : Entry
  originalScope : Section.Scope
  assignment : ws = writes (format src) cacheSection program
  sh : Area
  ph : Area
  names : Dynamic.Names
  path : ByteArray
  desc : ByteArray
  marked : Dynamic.cacheMarker src = true
  before : inspect src = .ok ⟨some (some desc),[desc]⟩
  execution : ResolutionNote.drop src = .ok (emit src ws)
  absent : inspect (emit src ws) = .ok ⟨none,[]⟩
  initial : readDirectory src = .ok ((ph,originalPrograms),(sh,originalSections))
  namedOwner : Section.named? src sectionName = .ok (some cacheSection)
  input : FitPath.FreshNames src names path
  namesKept : FitPath.FreshNames (emit src ws) names path
  memory : Dynamic.MemorySupport × List Area
  memoryRead : storage src originalPrograms originalSections = .ok memory
  kept : ∀ a ∈ memory.2 ++ (originalSections.toList.filter (fun t => t.kind != 8 && t.base != cacheSection.base)).map (·.file),
    a.stop ≤ src.size → a.bytes (emit src ws) = a.bytes src
  scope : Section.scope src = .ok originalScope
  sections : Section.scope (emit src ws) = .ok (originalSections.map (cleared cacheSection),originalScope.2)
  programs : Section.rows (emit src ws) true = .ok (ph,originalPrograms.map (cleared program))

def remove (src : ByteArray) : Option (Removed src) := do
  let ⟨marked⟩ ← verified (Dynamic.cacheMarker src = true)
  let f := format src
  let ⟨some s,selected⟩ ← acquire (Section.named? src sectionName) | none
  let ⟨((pt,ps),(st,ss)),directory⟩ ← acquire (readDirectory src)
  let ⟨scope,hScope⟩ ← acquire (Section.scope src)
  let ⟨owner,middle⟩ ← verified ([Area.mk 0 f.headerSize,pt,st].all (!s.file.overlaps ·) ∧ s.base+f.stride false ≠ st.stop)
  let ⟨true,unowned⟩ ← acquire (unreferenced f src ss ((s.base-st.pos)/f.stride false)) | none
  let ⟨support,memory⟩ ← acquire (storage src ps ss)
  let (pre,remaining) := ps.toList.span (fun p => p.kind != 4)
  let p::post := remaining | none
  let ⟨shape,outside,carrier⟩ ← verified (ps.toList = pre ++ p :: post ∧
    (∀ t ∈ pre ++ post, irrelevant s t = true) ∧ p.kind = 4 ∧ p.file = s.file ∧ p.file.len = p.extent ∧ s.file.len > 0)
  let bytes := s.file.bytes src
  let some d := (scan f bytes 4).1.head? | none
  let ⟨before⟩ ← verified ((inspect src).toOption = some ⟨some (some d),[d]⟩)
  let ⟨record,exact⟩ ← verified ((scan f bytes 4).1.head? = some d ∧ encode f d = bytes)
  let ⟨mapped,origins⟩ ← acquire (mappedNotes src ps p)
  let ⟨matched⟩ ← verified (mapped.all fun b => b.extract 0 b.size == bytes && (scan f (b.extract 0 0) p.alignment).2 == 0)
  let ws := writes f s p
  let ⟨framed⟩ ← verified (preserves src (support.2 ++ (ss.toList.filter (fun t => t.kind != 8 && t.base != s.base)).map (·.file)) ws)
  let view := View.schedule src ws
  let secs := ss.map (cleared s)
  let progs := ps.map (cleared p)
  let ⟨projectS,projectP,others,noneMapped⟩ ← verified ((Section.scope view).toOption = some (secs,scope.2) ∧
    (Section.rows view true).toOption = some (pt,progs) ∧
    (∀ e ∈ secs[1:].toList, (StringPool.lookup scope.2 e.nameIndex).toOption.any (· != sectionName) = true) ∧
    ∀ e ∈ progs.toList, e.kind ≠ 4)
  have scopeOut : Section.scope (emit src ws) = .ok (secs,scope.2) := by simpa only [view,View.schedule_eq] using okOfSome projectS
  have phOut : Section.rows (emit src ws) true = .ok (pt,progs) := by simpa only [view,View.schedule_eq] using okOfSome projectP
  have retired := emptyRead (show Section.named? (emit src ws) sectionName = .ok none by
    simp only [Section.named?,scopeOut,bind,Except.bind]; exact nameAbsent _ _ others) phOut (fun a h => noneMapped a (by simpa using h))
  let ⟨ns,linked⟩ ← acquire (Dynamic.read src)
  let ⟨some path,printed⟩ ← acquire (Dynamic.printPath? src) | none
  let ⟨trueNames⟩ ← verified ((Dynamic.pathNames? src).toOption = some (some ns))
  let ⟨fresh,geom⟩ ← predicted src ws
  let ⟨retained⟩ ← FitPath.fittingNames src ws fresh ns path geom
  return ⟨ws,ss,ps,p,s,scope,rfl,st,pt,ns,path,d,marked,okOfSome before,sourceDrop selected directory owner unowned memory middle
    shape outside carrier record exact origins matched framed retired,retired,directory,selected,⟨linked,okOfSome trueNames,printed⟩,retained,support,memory,
    (fun a ha room => OldStorage.emit_keeps src ws _ a framed ha room),hScope,scopeOut,phOut⟩
theorem Removed.unmarked (r : Removed src) : Dynamic.cacheMarker (emit src r.ws) = false := markerGone r.absent

/-- The ordinary changed-cache route now calls the actual edit with these forecast bytes.
    It still checks for a surviving note at that edit's returned file. -/
theorem Removed.resume (r : Removed src) (applyEdit : ByteArray → Except String ByteArray) :
    ResolutionCache.edit src (fun _ => pure true) applyEdit = (do
      let file ← applyEdit (emit src r.ws)
      unless (← inspect file) == (⟨none,[]⟩ : Views) do throw "edited ELF has inconsistent resolution note"
      return file) := by
  simp only [ResolutionCache.edit,r.marked,r.before,r.execution,
    ite_true,bind,Except.bind,pure,Except.pure]

end CachedSource
