import Editor.Window
import Editor.SectionSymbols
import ElfTheory.NeededRead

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

private theorem frame (src : ByteArray) (ws : Writes) (room : fits src.size ws) :
    (emit src ws).size = src.size ∧ ∀ a : Area, (∀ w ∈ ws, away a w) → a.bytes (emit src ws) = a.bytes src := by
  induction ws generalizing src with
  | nil => exact ⟨rfl,fun _ _ => rfl⟩
  | cons w rest ih =>
    rcases w with ⟨p,x⟩
    simp only [fits,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at room
    obtain ⟨pre,old,post,start,width,source,written⟩ := splitWrite src x p room.1
    have size : (x.copySlice 0 src p x.size).size = src.size := by rw [← written,← source]; simp [width]
    obtain ⟨last,kept⟩ := ih (x.copySlice 0 src p x.size) (by simpa only [fits,size] using room.2)
    refine ⟨last.trans size,fun a apart => (kept a fun _ h => apart _ (List.mem_cons_of_mem _ h)).trans ?_⟩
    rw [← written,← source]
    exact a.bytes_replace _ _ _ _ width.symm (by simpa only [start,width] using apart (p,x) (by simp))

@[simp] theorem Bounds.size_materialize (b : Bounds) (src : ByteArray) (n : Nat) :
    (b.materialize src n).size = src.size := by
  unfold materialize schedule
  split
  · exact (frame src b.writes ‹_›).1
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
    readableTail? src ps ss [header,ph,sh] {pool with file := original l, extent := (original l).len}
      load n (!moved) (sameFlags := moved) (withinLoad := !moved)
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
  obtain ⟨room,_,apart,_⟩ := acquired h
  rw [Bounds.view_eq,View.area_source]
  simpa only [Bounds.materialize,Bounds.schedule,room,ite_true] using (frame src b.writes room).2 (original l) apart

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
  have sz := (frame src b.declarations bound.1).1
  obtain ⟨pre,old,post,start,_,_,written⟩ := splitWrite (emit src b.declarations) ((original l).bytes src)
    b.target.pos (by simpa only [sz] using bound.2)
  rw [Bounds.view_eq,View.area_source,Bounds.materialize,Bounds.schedule,ite_eq_left room]
  simp only [Bounds.writes,copy,Option.toList_some,List.map_singleton,emit,List.foldl_append,
    List.foldl_cons,List.foldl_nil]
  change (⟨b.target.pos,(original l).len⟩ : Area).bytes (((original l).bytes src).copySlice 0 (emit src b.declarations) _ _) = _
  rw [← written]
  change (pre ++ (original l).bytes src ++ post).extract b.target.pos (b.target.pos+(original l).len) = _
  rw [← start,← sized,← ByteArray.size_append,ByteArray.extract_append_size_left]
  exact ByteArray.extract_append_eq_right rfl (by simp)

end ElfTheory.TableExtent
