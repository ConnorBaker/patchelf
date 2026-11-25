import JointWords
open Editor Header Dynamic FileReading JointFile
open private format_head from Named
open private E Image image imageAt Image.ps Image.ss Image.dynamic Image.has Image.pool Image.placementReads
  Image.references Image.dynamicObjects Image.objectValues readings nameIndex place precedingSpace keepDynamicObjects programFor
  Image.mk Image.metadata Image.strtab Image.load Image.pointer Image.length Image.active Image.operandQuery
  Image.operands Reference.mk Operand.index readPath require backing effectiveRead sourcePages observedAt from Editor.Dynamic

set_option maxHeartbeats 1600000
namespace DirectJointSource

def pathTag (force : Bool) : Nat := if force then 15 else 29

local instance : LawfulBEq Role where
  eq_of_beq := by intro a b h; cases a <;> cases b <;> simp_all [BEq.beq,instBEqRole.beq]
  rfl := by intro a; cases a <;> simp [BEq.beq,instBEqRole.beq]

/-- Read dynamic, symbol and version names through original byte windows and the proposed writes. -/
private def namesAt (v : View) : Except String Observations := do
  let g ← imageAt v
  let ops ← (Image.operandQuery g v.size).run.run v
  return readings (← ops.mapM fun op => do
    let n ← StringPool.lookup (Image.pool g) (Operand.index op)
    pure (Reference.mk op n))

private theorem names_source (b : ByteArray) : namesAt (.source b) = observe b := by
  simp [namesAt,observe,Image.references,Image.operands,View.source_size]

private def namedPath (b : ByteArray) (ws : Writes) (requested : ByteArray) :
    Option (PLift (printPath? (emit b ws) = .ok (some requested))) := do
  let q ← Fit.Named.project b ws
  let ⟨h⟩ ← verified ((readPath q.pool q.words).toOption = some requested)
  return ⟨q.read requested (okOfSome h) (fun _ _ p => pure p)⟩

/-- File and VM coordinates, byte length, declared alignment and ELF word width at the elected root. -/
def coordinates (src : ByteArray) : Except String (Nat × Nat × Nat × Nat × Nat) := do
  let d := Image.dynamic (← image src)
  return (d.file.pos,d.va,d.file.len,d.alignment,(format src).width)

def alignedExtension (src out : ByteArray) : Prop :=
  ∃ pos va len align width, coordinates src = .ok (pos,va,len,align,width) ∧
    coordinates out = .ok (pos-4*width,va-4*width,len+4*width,align,width) ∧
    va % max 1 align = 0 ∧ (va-4*width) % max 1 align = 0

/-- Retain sequence and operands outside the two string-pool coordinates that placement may change. -/
def fixedWords (rows : List WordRow) := rows.filter fun r => r.1 != 5 && r.1 != 10

private def withExtent (v : Image) (d : Entry) : Image :=
  Image.mk (Image.ss v) (Image.ps v) (Image.metadata v) (Image.strtab v) (Image.load v)
    d (Image.pointer v) (Image.length v) (Image.active v) (Image.pool v)

/-- Elect the DYNAMIC extent on the layout, then read its indexed objects on the given file. -/
def objectsAt (file layout : ByteArray) := do
  let v ← image file
  Image.dynamicObjects (withExtent v (Image.dynamic (← image layout))) file

structure Offer (src name : ByteArray) (page : Option Nat) (force := false) where
  out : ByteArray
  inner : jointPathFlags src (pathTag force) name page = .ok out
  words : ∃ i before after, prefixWords src = .ok before ∧
    prefixWords out = .ok ([(pathTag force,i),(flags1,nodeflib)] ++ after) ∧ fixedWords before = fixedWords after
  names : ∃ old, observe src = .ok old ∧ observe out = .ok (insertedNames false (pathTag force) [name] old)
  path : printPath? out = .ok (some name)
  objects : ∃ readings, objectsAt src out = .ok readings ∧ objectsAt out out = .ok readings
  aligned : alignedExtension src out
  debugger : ∃ addr, debuggerSlot (.source src) = some addr ∧ debuggerSlot (.source out) = some addr

/-- Predict a joint file by assigning its string pool and its two rows from the source.
    Re-elect the affected objects on the old and scheduled bytes in the enlarged interval. -/
def fromOriginal (src name : ByteArray) (page : Option Nat := none) (force := false) : Option (Offer src name page force) := do
  let ⟨v,hv⟩ ← Wheel.acquire (image src)
  let ⟨absent⟩ ← verified (((pathTag force == 15 || pathTag force == 29) && !name.isEmpty && !name.data.contains 0 &&
    !cacheMarker src && !Image.has v 15 && !Image.has v 29 && !Image.has v flags1) = true)
  let ⟨refs,hrefs⟩ ← Wheel.acquire (Image.references v src)
  let ⟨(i,pool),hi⟩ ← Wheel.acquire ((nameIndex 0 name false).run (Image.pool v))
  let ⟨poolWrites,hp⟩ ← Wheel.acquire (place v src pool page)
  let staged := emit src poolWrites
  let ⟨active,hs⟩ ← Wheel.acquire (image staged)
  let b := Image.dynamic v
  let ⟨source,hsource⟩ ← Wheel.acquire (prefixWords src)
  let ⟨old,hold⟩ ← Wheel.acquire (prefixWords staged)
  let ⟨kept⟩ ← verified (fixedWords source = fixedWords old)
  let rows := [(pathTag force,i),(flags1,nodeflib)]
  let f := format staged
  let ⟨space,hspace⟩ ← Wheel.acquire (precedingSpace v active staged (rows.length*(2*f.width)))
  let ⟨ws,hrows⟩ ← Wheel.acquire (space.assignment staged (prefixBytes f rows .empty))
  let out := emit staged ws
  let view := View.schedule staged ws
  let ⟨fresh,hf⟩ ← Wheel.acquire (imageAt view)
  have hf' : image out = .ok fresh := by simpa only [view,View.schedule_eq] using hf
  let d := Image.dynamic fresh
  let ⟨elected⟩ ← verified ((d.file == space.dynamic.file && d.va == space.dynamic.va) = true)
  let orig := withExtent v d
  let ⟨before,hbefore⟩ ← Wheel.acquire (Image.dynamicObjects orig src)
  let ⟨after,hafter⟩ ← Wheel.acquire ((Image.objectValues fresh).run.run view)
  have hafter' : Image.dynamicObjects fresh out = .ok after := by
    simpa only [view,View.schedule_eq,Image.dynamicObjects,out] using hafter
  let ⟨unchanged⟩ ← verified ((before == after) = true)
  have objects : keepDynamicObjects orig fresh src out = .ok () := by
    simp only [keepDynamicObjects]; split <;> simp [hbefore,hafter',unchanged,require,bind,Except.bind,pure,Except.pure]
  let ⟨words,hw⟩ ← Wheel.acquire (wordsAt view)
  have hw' : prefixWords out = .ok words := by simpa only [view,View.schedule_eq,words_source] using hw
  let ⟨hpath⟩ ← namedPath staged ws name
  let ⟨names,hn⟩ ← Wheel.acquire (namesAt view)
  have hnames : observe out = .ok names := by simpa only [view,View.schedule_eq,names_source] using hn
  let ⟨wordReq⟩ ← verified (words = rows ++ old)
  let ⟨nameReq⟩ ← verified (names = insertedNames false (pathTag force) [name] (readings refs))
  have requested : (words == rows ++ old && (some name : Option ByteArray) == some name &&
      names == insertedNames false (pathTag force) [name] (readings refs)) = true := by simp [wordReq,nameReq]
  let w := (format src).width
  let ⟨geom⟩ ← verified ((d.file.pos,d.va,d.file.len,d.alignment,(format (view.read 0 64)).width) =
    (b.file.pos-4*w,b.va-4*w,b.file.len+4*w,b.alignment,w))
  have co : coordinates out = .ok (b.file.pos-4*w,b.va-4*w,b.file.len+4*w,b.alignment,w) := by
    simp only [coordinates,hf',bind,Except.bind,pure,Except.pure]
    apply congrArg (Except.ok (ε := String))
    rw [format_head out]
    simpa [view,View.schedule_eq,View.source,d,out] using geom
  let ⟨halign⟩ ← verified (b.va % max 1 b.alignment = 0 ∧ (4*w) % max 1 b.alignment = 0)
  have aligned := Nat.mod_eq_zero_of_dvd (Nat.dvd_sub (Nat.dvd_of_mod_eq_zero halign.1) (Nat.dvd_of_mod_eq_zero halign.2))
  let ⟨addr,dbg⟩ ← (debuggerSlot (.source src)).attach
  let ⟨hdbg⟩ ← verified (debuggerSlot view = some addr)
  have actual : jointPathFlags src (pathTag force) name page = .ok out := by
    dsimp only [orig,withExtent,d] at objects elected
    dsimp only [f,rows,staged,out] at hs hold hspace hrows hf' hw' hpath hnames requested objects ⊢
    simp only [jointPathFlags,hv,bind,Except.bind,require,absent,ite_true,hrefs,hi,hp,pure,Except.pure,
      hs,hspace,hold,hrows,hf',elected,objects,hw',hpath,hnames,requested]
    rfl
  have objectEq : before = after := by simpa using unchanged
  have origRead : objectsAt src out = .ok before := by
    simpa only [objectsAt,hv,hf',bind,Except.bind] using hbefore
  have finalRead : objectsAt out out = .ok after := by
    have eta : withExtent fresh (Image.dynamic fresh) = fresh := rfl
    simpa only [objectsAt,hf',bind,Except.bind,eta] using hafter'
  return ⟨out,actual,⟨i,source,old,hsource,wordReq ▸ hw',kept⟩,⟨_,observedAt hv hrefs,nameReq ▸ hnames⟩,hpath,⟨before,origRead,objectEq ▸ finalRead⟩,
    ⟨_,_,_,_,_,by simp only [coordinates,hv,bind,Except.bind,pure,Except.pure]; rfl,co,halign.1,aligned⟩,
    ⟨addr,by simpa using dbg,by simpa only [view,View.schedule_eq] using hdbg⟩⟩
end DirectJointSource
