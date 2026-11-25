import JointWords
open Editor Header Dynamic FileReading JointFile
open private format_head from Named
open private E Image image imageAt Image.ps Image.ss Image.dynamic Image.has Image.pool Image.placementReads
  Image.references Image.dynamicObjects Image.objectValues readings nameIndex place anchoredPrefix programFor
  Image.mk Image.metadata Image.strtab Image.load Image.pointer Image.length Image.active Image.operandQuery
  Image.operands Reference.mk Operand.index readPath require backing effectiveRead sourcePages observedAt from Editor.Dynamic

set_option maxHeartbeats 1600000
namespace JointSource

def pathTag (force : Bool) : Nat := if force then 15 else 29

local instance : LawfulBEq Role where
  eq_of_beq := by intro a b h; cases a <;> cases b <;> simp_all [BEq.beq,instBEqRole.beq]
  rfl := by intro a; cases a <;> simp [BEq.beq,instBEqRole.beq]

/-- Original geometry and active readers supporting the first physical order tried by jointPrefix. -/
private def preceding (v : Image) (src : ByteArray) (i : Nat) (force : Bool) :
    Option {ws : Writes // anchoredPrefix v src [(pathTag force,i),(flags1,nodeflib)] = .ok (emit src ws)} := do
  let d := Image.dynamic v
  let ps := Image.ps v
  let ss := Image.ss v
  let f := format src
  let bytes := prefixBytes f [(pathTag force,i),(flags1,nodeflib)] .empty
  let n := bytes.size
  let size := d.file.len+n
  let ⟨maybe,hp0⟩ ← Wheel.acquire (programFor ps d)
  let ⟨known⟩ ← verified (maybe.isSome = true)
  let p := maybe.get known
  have hp : programFor ps d = .ok (some p) := by simpa [p] using hp0
  let ⟨phys,hphys⟩ ← Wheel.acquire (f.read src (p.base+f.physical) f.width)
  let ⟨bounds⟩ ← verified ((p.extent == d.file.len && n ≤ d.file.pos && n ≤ d.va && n ≤ phys &&
    size < f.limit && n % max 1 d.alignment == 0) = true)
  let pos := d.file.pos-n
  let va := d.va-n
  let ⟨_,back⟩ ← Wheel.acquire (backing ps {d with file := ⟨pos,size⟩, va := va})
  let ⟨space⟩ ← verified ((effectiveRead ps (sourcePages ps none) pos va size && directoryFree src pos n &&
    ss.all (fun s => !s.file.overlaps ⟨pos,n⟩ && !(Area.mk va n).overlaps ⟨s.va,s.extent⟩)) = true)
  let ⟨(mem,seen),readers⟩ ← Wheel.acquire (Image.placementReads v src)
  let ⟨free⟩ ← verified (mem.destinations.all (fun a => !a.overlaps ⟨va,n⟩) = true)
  let set := fun (program : Bool) (base : Nat) =>
    [f.putWord base (f.rowOffset program) pos, f.putWord base (f.rowAddress program) va,
     f.putWord base (f.rowSize program) size]
  let ws := [(pos,bytes),f.putWord p.base f.physical (phys-n),f.putWord p.base f.memorySize size] ++
    set true p.base ++ set false d.base
  let ⟨retained⟩ ← verified (preserves src (seen ++ (ss.toList.filter (·.kind != 8)).map (·.file)) ws = true)
  have noDebug : [(pathTag force,i),(flags1,nodeflib)].any (·.1 == 21) = false := by cases force <;> rfl
  have actual : anchoredPrefix v src [(pathTag force,i),(flags1,nodeflib)] = .ok (emit src ws) := by
    dsimp only [ps,ss,f,d,ws,set,size,va,pos,n,bytes] at hp hphys bounds back space readers free retained ⊢
    simp only [anchoredPrefix,hp,hphys,back,readers,bind,Except.bind,require,bounds,space,free,retained,ite_true,
      pure,Except.pure,noDebug]
    rfl
  return ⟨ws,actual⟩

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
  inner : jointPrefix src (pathTag force) name page = .ok out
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
  let a := Image.dynamic active
  let ⟨same⟩ ← verified ((a.file == b.file && a.va == b.va) = true)
  let ⟨source,hsource⟩ ← Wheel.acquire (prefixWords src)
  let ⟨old,hold⟩ ← Wheel.acquire (prefixWords staged)
  let ⟨kept⟩ ← verified (fixedWords source = fixedWords old)
  let rows := [(pathTag force,i),(flags1,nodeflib)]
  let ⟨ws,hrows⟩ ← preceding active staged i force
  let out := emit staged ws
  let view := View.schedule staged ws
  let ⟨fresh,hf⟩ ← Wheel.acquire (imageAt view)
  have hf' : image out = .ok fresh := by simpa only [view,View.schedule_eq] using hf
  let d := Image.dynamic fresh
  let ⟨_,hback⟩ ← Wheel.acquire (backing (Image.ps v) d)
  let orig := withExtent v d
  let ⟨before,hbefore⟩ ← Wheel.acquire (Image.dynamicObjects orig src)
  let ⟨after,hafter⟩ ← Wheel.acquire ((Image.objectValues fresh).run.run view)
  have hafter' : Image.dynamicObjects fresh out = .ok after := by
    simpa only [view,View.schedule_eq,Image.dynamicObjects,out] using hafter
  let ⟨unchanged⟩ ← verified ((effectiveRead (Image.ps v) (sourcePages (Image.ps v) none)
    d.file.pos d.va d.file.len && before == after) = true)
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
  have actual : jointPrefix src (pathTag force) name page = .ok out := by
    dsimp only [a,b] at same
    dsimp only [d,orig,withExtent] at hback hbefore unchanged
    dsimp only [staged,out] at hs hold hrows hf' hafter' hw' hpath hnames ⊢
    dsimp only [rows] at requested
    simp only [jointPrefix,hv,bind,Except.bind,require,absent,ite_true,hrefs,hi,hp,pure,Except.pure,
      hs,same,hold,hrows,hf',hback,hbefore,hafter',unchanged,hw',hpath,hnames,requested]
    rfl
  have objects : before = after := eq_of_beq (Bool.and_eq_true_iff.mp unchanged).2
  have origRead : objectsAt src out = .ok before := by
    simpa only [objectsAt,hv,hf',bind,Except.bind] using hbefore
  have finalRead : objectsAt out out = .ok after := by
    have eta : withExtent fresh (Image.dynamic fresh) = fresh := rfl
    simpa only [objectsAt,hf',bind,Except.bind,eta] using hafter'
  return ⟨out,actual,⟨i,source,old,hsource,wordReq ▸ hw',kept⟩,⟨_,observedAt hv hrefs,nameReq ▸ hnames⟩,hpath,⟨before,origRead,objects ▸ finalRead⟩,
    ⟨_,_,_,_,_,by simp only [coordinates,hv,bind,Except.bind,pure,Except.pure]; rfl,co,halign.1,aligned⟩,
    ⟨addr,by simpa using dbg,by simpa only [view,View.schedule_eq] using hdbg⟩⟩
end JointSource
