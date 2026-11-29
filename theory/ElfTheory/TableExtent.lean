import Editor.Window
import Editor.Frame
import Editor.SectionSymbols
import ElfTheory.PoolUses

namespace ElfTheory.TableExtent
open Editor.Header

/-- The elected table location, declarations which point there, and original
    file mappings that could observe the extension of a LOAD. -/
structure Location where
  target : Area
  declarations : Writes
  mapped : List Area

structure Bounds extends Location where
  copy : Option ByteArray

def Bounds.writes (b : Bounds) : Writes :=
  b.declarations ++ b.copy.toList.map (b.target.pos,·)

def Bounds.sites (b : Bounds) : List Area :=
  b.target :: b.mapped ++ b.declarations.map (fun (p,x) => ⟨p,x.size⟩)

private def fits (size : Nat) (ws : Writes) := ws.all fun (p,x) => p+x.size ≤ size

def Bounds.schedule (b : Bounds) (src : ByteArray) :=
  if fits src.size b.writes then b.writes else []

def Bounds.view (b : Bounds) (src : ByteArray) (_n : Nat) := View.schedule src (b.schedule src)

def Bounds.materialize (b : Bounds) (src : ByteArray) (_n : Nat) := emit src (b.schedule src)

theorem Bounds.view_eq (b : Bounds) (src : ByteArray) (n : Nat) :
    b.view src n = View.source (b.materialize src n) := View.schedule_eq ..

private abbrev away (a : Area) (w : Nat × ByteArray) := a.stop ≤ w.1 ∨ w.1+w.2.size ≤ a.pos

@[simp] theorem Bounds.size_materialize (b : Bounds) (src : ByteArray) (n : Nat) :
    (b.materialize src n).size = src.size := by
  unfold materialize schedule
  split
  · exact OldStorage.emit_bounded_size _ _ (by simpa [fits,List.all_eq_true] using ‹fits src.size b.writes›)
  · rfl

/-- The least common extent of co-origin loader and linked-section consumers.
    Acquisition verifies the linked extent against its own section row. -/
def original (l : NeededRead.Layout) : Area := ⟨l.pool.pos,max l.pool.len l.linkedNamesLen⟩

private def room? (src : ByteArray) (l : NeededRead.Layout) (n : Nat) (moved : Bool) : Option Location := do
  let ((ph,ps),(sh,ss)) ← (directory src).toOption
  let [dynamic] := ps.toList.filter (·.kind == 2) | none
  let [declared] := ss.toList.filter (·.kind == 6) | none
  let pool ← ss[declared.info]?
  guard (declared.file == dynamic.file && declared.va == dynamic.va && pool.kind == 3 &&
    pool.file.pos == l.pool.pos && pool.file.len == l.linkedNamesLen && pool.va == l.poolVA &&
    (original l).len < n && n < 2^64)
  let f := format src
  let header : Area := ⟨0,f.headerSize⟩
  let d : Area := ⟨l.poolSizeWord,8⟩
  let s : Area := ⟨pool.base+f.rowSize false,8⟩
  guard (dynamic.file.covers d && sh.covers s && !s.overlaps d && !header.overlaps s &&
    !ph.overlaps s && [header,ph,sh].all (!·.overlaps d))
  let tail ← ps.toList.findSome? fun load => do
    let offer := fun minimum => readableTail? src ps ss [header,ph,sh]
      {pool with file := original l, extent := (original l).len}
      load n (!moved) minimum (sameFlags := moved) (withinLoad := !moved)
    let first ← offer 0
    if !moved || first.writes.isEmpty then return first
    let words := first.writes.map fun (p,b) => Area.mk p b.size
    let (_,obs) ← ((PoolUses.queryWith words src.size l).run src).toOption
    let sections := ss.toList.filterMap fun t => if t.kind == 8 then none else some t.file
    let segments := ps.toList.filterMap fun t => if [1,6].contains t.kind then none else some t.file
    let mask := f.observedWordMask words (sections ++ segments ++ obs.flatMap (fun o => o.2.map Prod.fst))
    let agrees := extentMatches load mask n
    if agrees first.pos then return first
    let align := max 1 pool.alignment
    let atIndex := fun i => first.pos+(i+1)*align
    let i ← (0...(min 4096 (src.size-first.pos-n)/align)).iter.find? (fun i => agrees (atIndex i))
    offer (atIndex i)
  guard (!moved || (dynamic.file.covers ⟨l.poolPointerWord,8⟩ &&
    decide ([header,ph,sh,dynamic.file].Pairwise (fun a b => a.overlaps b = false))))
  let held := [header,ph,sh] ++ ps.toList.filterMap fun p => if [1,6].contains p.kind then none else some p.file
  let (decls,syms) ← (Editor.Dynamic.sectionBinding src ss pool declared.info tail.pos tail.va n held).toOption
  let pointer := if moved then [f.putWord l.poolPointerWord 0 tail.va] else []
  let fields := tail.writes ++ pointer ++ [f.putWord d.pos 0 n] ++ decls ++ syms
  guard (!moved || decide (fields.Pairwise (fun (p,x) (q,y) => (Area.mk p x.size).overlaps ⟨q,y.size⟩ = false)))
  return ⟨⟨tail.pos,n⟩,fields,fileReaders ps [tail.memory]⟩

private def bind (src : ByteArray) (old : Area) (loc : Location) : Bounds :=
  ⟨loc,if loc.target.pos = old.pos then none else some (old.bytes src)⟩

/-- Bind an original pool either to its enlarged interval or to a fresh readable
    location. Its original bytes and the destination payload frame the declarations. -/
def acquire? (src : ByteArray) (l : NeededRead.Layout) (n : Nat) (moved := false) : Option Bounds :=
  ((room? src l n moved).map (bind src (original l))).filter fun b =>
    fits src.size b.writes && decide ((original l).stop ≤ src.size ∧ (∀ w ∈ b.writes, away (original l) w) ∧
      ∀ w ∈ b.declarations, away b.target w)

private theorem acquired (h : acquire? src l n moved = some b) :
    fits src.size b.writes ∧ (original l).stop ≤ src.size ∧ (∀ w ∈ b.writes, away (original l) w) ∧
      b.copy = (if b.target.pos = (original l).pos then none else some ((original l).bytes src)) := by
  obtain ⟨choice,ok⟩ := Option.filter_eq_some_iff.mp h
  obtain ⟨loc,_,rfl⟩ := Option.map_eq_some_iff.mp choice
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ⟨ok.1,ok.2.1,ok.2.2.1,rfl⟩

theorem acquire_pool (h : acquire? src l n moved = some b) :
    (b.view src n).area (original l) = (original l).bytes src := by
  obtain ⟨room,bound,apart,_⟩ := acquired h
  rw [Bounds.view_eq,View.area_source]
  simpa only [Bounds.materialize,Bounds.schedule,room,ite_true] using OldStorage.emit_apart src b.writes (original l) bound apart

theorem acquire_copy (h : acquire? src l n moved = some b) :
    (b.view src n).area ⟨b.target.pos,(original l).len⟩ = (original l).bytes src := by
  by_cases fixed : b.target.pos = (original l).pos
  · simpa only [fixed] using acquire_pool h
  obtain ⟨room,oldRoom,_,copy⟩ := acquired h
  simp only [ite_eq_right fixed] at copy
  have sized : ((original l).bytes src).size = (original l).len := by
    unfold Area.stop at oldRoom
    simp [Area.bytes,Area.stop,ByteArray.size_extract,Nat.min_eq_left oldRoom]
  have bound := room
  simp only [Bounds.writes,copy,Option.toList_some,List.map_singleton,fits,List.all_append,
    List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true,decide_eq_true_eq] at bound
  have sz := OldStorage.emit_bounded_size src b.declarations (by simpa [fits,List.all_eq_true] using bound.1)
  rw [Bounds.view_eq,View.area_source,Bounds.materialize,Bounds.schedule,ite_eq_left room]
  simp only [Bounds.writes,copy,Option.toList_some,List.map_singleton,emit,List.foldl_append,
    List.foldl_cons,List.foldl_nil]
  change (⟨b.target.pos,(original l).len⟩ : Area).bytes (((original l).bytes src).copySlice 0 (emit src b.declarations) _ _) = _
  have room' : b.target.pos ≤ (emit src b.declarations).size := by rw [sz]; have := bound.2; omega
  change ((original l).bytes src |>.copySlice 0 (emit src b.declarations) b.target.pos _).extract b.target.pos (b.target.pos+(original l).len) = _
  simpa only [sized,Nat.min_eq_left room'] using
    (OldStorage.copy_window (emit src b.declarations) ((original l).bytes src) b.target.pos).1

end ElfTheory.TableExtent
