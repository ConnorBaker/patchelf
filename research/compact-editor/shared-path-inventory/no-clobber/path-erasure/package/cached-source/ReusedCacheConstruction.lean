import ReusedCacheViews
import WheelDirectory
import Named
open Editor Header ResolutionNote FileReading
open private zeros storage checked Editor.ResolutionNote.insert from Editor.ResolutionNote
open private Fit.Named.format_head from Named
namespace ReusedCache
def spans (ps ss : Array Entry) (observed : List Area) := observed ++ (ss.toList.filter (·.kind != 8)).map (·.file) ++
    (ps.toList.filter (fun p => p.kind != 1 && p.kind != 6)).map (·.file)

def metadata (f : Format) (src : ByteArray) (st : Area) (ss : Array Entry) (ph : Entry)
    (edge index pos va size : Nat) : Nat × Writes :=
  let put := f.putWord ph.base
  let pg := [put (f.rowOffset true) pos,put (f.rowAddress true) va,put f.physical va,
    put (f.rowSize true) size,put f.memorySize size,put (f.rowAlignment true) 4]
  let tablePos := aligned edge f.width
  let table := st.bytes src
  let row := emit (zeros (f.stride false)) [(0,f.encode index 4),(4,f.encode 7 4),
    f.putWord 0 8 2,f.putWord 0 (f.rowOffset false) pos,f.putWord 0 (f.rowAddress false) va,
    f.putWord 0 (f.rowSize false) size,f.putWord 0 (f.rowAlignment false) 4]
  (tablePos+table.size+row.size,pg ++ [f.putWord 0 (f.pick 32 40) tablePos,(f.pick 48 60,f.encode (ss.size+1) 2),
    (edge,zeros (tablePos-edge) ++ table ++ row)])

structure Output (src desc : ByteArray) where
  first : Writes
  second : Writes
  changed : src ≠ emit (emit src first) second
  output : publish src desc none = .ok (emit (emit src first) second)
  observations : inspect (emit (emit src first) second) = .ok ⟨some (some desc),[desc]⟩
  empty : inspect src = .ok ⟨none,[]⟩

theorem insertion {src desc : ByteArray} {pt st at0 at1 : Area} {ps ss staged final : Array Entry}
    {nameTable ph p : Entry} {m : Dynamic.MemorySupport} {observed : List Area} {flags pos va edge : Nat} {first : Writes}
    (valid : validDescriptor desc = true) (dir : readDirectory src = .ok ((pt,ps),(st,ss)))
    (hname : Section.stringTable src ss = .ok nameTable) (hf : (format src).read src (nameTable.base+8) (format src).width = .ok flags)
    {ix : { i // StringPool.lookup (nameTable.file.bytes src) i = .ok sectionName }}
    (stored : StringPool.stored (nameTable.file.bytes src) sectionName = some ix)
    (noNote : ps.any (·.kind == 4) = false) (nonzero : nameTable.va ≠ 0) (permNames : flags &&& 2 = 0)
    (count : ss.size+1 < 0xff00) (size : desc.size < 2^32) (mem : storage src ps ss = .ok (m,observed))
    (f := format src) (record := encode f desc) (spansRead := spans ps ss observed)
    (chosen : Dynamic.freshPlace src record ps ss [⟨0,f.headerSize⟩,pt,st] m spansRead 4 none (some 4) = .ok (pos,va,first))
    (allowed : preserves src spansRead first = true)
    (initial : Section.rows (emit src first) true = .ok (at0,staged)) (found : staged.find? (·.kind == 4) = some ph)
    (edgeEq : edge = (emit src first).size)
    (lay := metadata f src st ss ph edge ix.val pos va record.size)
    (width : lay.1 < f.limit) (hperm : preserves (emit src first) (fileReaders staged m.ranges ++ spansRead) lay.2 = true)
    (last : Section.rows (emit (emit src first) lay.2) true = .ok (at1,final))
    (reopened : final.find? (·.base == ph.base) = some p) {bytes : List ByteArray}
    (hback : mappedNotes (emit (emit src first) lay.2) final p = .ok bytes) (right : bytes.all (· == record) = true)
    (fmtEq : f = format src := by rfl) (bytesEq : record = encode f desc := by rfl)
    (spansEq : spansRead = spans ps ss observed := by rfl)
    (layEq : lay = metadata f src st ss ph edge ix.val pos va record.size := by rfl) :
    Editor.ResolutionNote.insert src desc none = .ok (emit (emit src first) lay.2) := by
  subst lay spansRead record f
  have noFourth (k : Entry → Bool) : ps.find? (fun p => p.kind == 4 && k p) = none := by
    apply Array.find?_eq_none.mpr
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Array.mem_iff_getElem.mp hx
    exact fun h => (Array.any_eq_false.mp noNote i hi) (show _ ∧ _ from by simpa only [Bool.and_eq_true] using h).1
  unfold Editor.ResolutionNote.insert
  have nz : (nameTable.va == 0) = false := by simpa using nonzero
  dsimp only [spans] at chosen allowed
  dsimp only [spans] at hperm
  simp only [valid,dir,hname,Bool.and_assoc,noFourth,noNote,Bool.and_false,Bool.false_and,Bool.false_eq_true,Option.isNone_none,
    Option.mapM_none,Option.getD_none,nz,↓reduceIte,stored,Option.isSome_some,
    Bool.or_true,Bool.and_true,hf,permNames,beq_self_eq_true,count,size,decide_true,
    bind,Except.bind,pure,Except.pure,mem,ByteArray.empty_append]
  simp only [chosen,allowed,↓reduceIte,
    initial,Option.all_none,Bool.and_true,found,ByteArray.size_empty,Nat.add_zero]
  simp only [Option.map_some,Option.getD_some,Nat.sub_zero,←edgeEq]
  erw [ite_eq_left width,ite_eq_left hperm,last]
  simp only [reopened]
  erw [hback]
  simp only [right,↓reduceIte]
  rfl

attribute [local irreducible] metadata Dynamic.freshPlace readers mapped permitted Wheel.acquire verified

structure Post (src desc : ByteArray) (first ws : Writes) (regions : List Area) (ph : Entry) (record : ByteArray) where
  area : Area
  ps : Array Entry
  p : Entry
  bytes : List ByteArray
  permit : preserves (emit src first) regions ws = true
  rows : Section.rows (emit (emit src first) ws) true = .ok (area,ps)
  selected : ps.find? (·.base == ph.base) = some p
  backing : mappedNotes (emit (emit src first) ws) ps p = .ok bytes
  agree : bytes.all (· == record) = true
  observations : inspect (emit (emit src first) ws) = .ok ⟨some (some desc),[desc]⟩

def post (src desc : ByteArray) (first ws : Writes) (regions : List Area) (ph : Entry) (record : ByteArray) :
    Option (Post src desc first ws regions ph record) := do
  let stage := View.schedule src first
  let ⟨licensed⟩ ← verified (permitted stage regions ws = true)
  let file := ws.foldl View.write stage
  let ⟨(pt,final),last⟩ ← Wheel.acquire (Section.rows file true)
  let ⟨p,reopened⟩ ← (final.find? (·.base == ph.base)).attach
  let ⟨bytes,back⟩ ← Wheel.acquire (mapped file final p)
  let fmt := format (file.read 0 64)
  let ⟨right,meaning⟩ ← verified (bytes.all (· == record) ∧
    (readers file fmt).toOption = some ⟨some (some desc),[desc]⟩)
  return (by
    have stageEq := View.schedule_eq src first
    have fileEq : file = View.source (emit (emit src first) ws) := by
      dsimp only [file,stage]; rw [stageEq]; exact View.schedule_eq _ _
    refine ⟨pt,final,p,bytes,?_,?_,reopened,?_,right,?_⟩
    · simpa only [stage,stageEq,permits_source] using licensed
    · simpa only [fileEq] using last
    · simpa only [fileEq,mapped_source] using back
    · simpa only [fmt,fileEq,View.read_source,←Fit.Named.format_head,readers_source] using okOfSome meaning)

theorem published (src desc : ByteArray) (first ws : Writes)
    (absent : inspect src = .ok ⟨none,[]⟩)
    (built : Editor.ResolutionNote.insert src desc none = .ok (emit (emit src first) ws))
    (pred : inspect (emit (emit src first) ws) = .ok ⟨some (some desc),[desc]⟩) :
    src ≠ emit (emit src first) ws ∧ publish src desc none = .ok (emit (emit src first) ws) := by
  constructor
  · intro h; rw [←h,absent] at pred; cases pred
  · unfold publish checked
    simp [Dynamic.witness_ok absent,built,Dynamic.witness_ok pred,bind,Except.bind,pure,Except.pure]
    rfl

abbrev Placement (src desc : ByteArray) := ∀ (ps ss : Array Entry) (pt st : Area) (m : Dynamic.MemorySupport) (rs : List Area),
  Option (Wheel.Witness (Dynamic.freshPlace src (encode (format src) desc) ps ss [⟨0,(format src).headerSize⟩,pt,st] m rs 4 none (some 4)))

def buildWith (src desc : ByteArray) (place : Placement src desc) : Option (Output src desc) := do
  let f := format src
  let ⟨empty,valid⟩ ← verified ((inspect src).toOption = some ⟨none,[]⟩ ∧ validDescriptor desc = true)
  let ⟨((pt,ps),(st,ss)),dir⟩ ← Wheel.acquire (readDirectory src)
  let ⟨nameTable,hname⟩ ← Wheel.acquire (Section.stringTable src ss)
  let ⟨flags,hf⟩ ← Wheel.acquire (f.read src (nameTable.base+8) f.width)
  let strings := nameTable.file.bytes src
  let ⟨ix,stored⟩ ← (StringPool.stored strings sectionName).attach
  let ⟨noNote,nonzero,permNames,count,size⟩ ← verified (ps.any (·.kind == 4) = false ∧
    nameTable.va ≠ 0 ∧ flags &&& 2 = 0 ∧ ss.size+1 < 0xff00 ∧ desc.size < 2^32)
  let ⟨(m,observed),mem⟩ ← Wheel.acquire (storage src ps ss)
  let spansRead := spans ps ss observed
  let record := encode f desc
  let ⟨(pos,va,first),chosen⟩ ← place ps ss pt st m spansRead
  let ⟨allowed⟩ ← verified (preserves src spansRead first = true)
  let stage := View.schedule src first
  let ⟨(_,staged),initial⟩ ← Wheel.acquire (Section.rows stage true)
  let ⟨ph,found⟩ ← (staged.find? (·.kind == 4)).attach
  let lay := metadata f src st ss ph stage.size ix.val pos va record.size
  let ⟨width⟩ ← verified (lay.1 < f.limit)
  let result ← post src desc first lay.2 (fileReaders staged m.ranges ++ spansRead) ph record
  return (by
    have stageEq := View.schedule_eq src first
    have built := insertion valid dir hname hf stored noNote nonzero permNames count size mem f record spansRead
      chosen allowed (by simpa only [stage,stageEq] using initial) found (congrArg View.size stageEq) lay
      width result.permit result.rows result.selected result.backing result.agree
    have ⟨changed,actual⟩ := published _ _ _ _ (okOfSome empty) built result.observations
    exact ⟨first,lay.2,changed,actual,result.observations,okOfSome empty⟩)

def build (src desc : ByteArray) := buildWith src desc fun ps ss pt st m rs =>
  Wheel.acquire (Dynamic.freshPlace src (encode (format src) desc) ps ss [⟨0,(format src).headerSize⟩,pt,st] m rs 4 none (some 4))
end ReusedCache
#print axioms ReusedCache.buildWith
