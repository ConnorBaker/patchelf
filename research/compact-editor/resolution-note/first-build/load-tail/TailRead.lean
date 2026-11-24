import WheelDirectory
import Backing
import Editor.ResolutionView

open Editor Header Dynamic ResolutionNote Acquisition
namespace TailRead

/-- Length after ordinary writes, including the clamping of writes starting past EOF. -/
def extent (n : Nat) (ws : Writes) := ws.foldl (fun size (p,raw) => max size (min size p+raw.size)) n

theorem extent_eq (src : ByteArray) (ws : Writes) : (emit src ws).size = extent src.size ws := by
  induction ws generalizing src with
  | nil => rfl
  | cons w rest ih =>
    obtain ⟨p,raw⟩ := w
    change (emit _ rest).size = extent (max src.size (min src.size p+raw.size)) rest
    rw [ih]
    congr 1
    simp [ByteArray.copySlice_eq_append,ByteArray.size_extract]
    omega

/-- An in-file program directory can describe appended bytes and changed LOAD fields. -/
def directory (src : ByteArray) (ws : Writes) : Option (Wheel.Witness (Section.rows (emit src ws) true)) := do
  let head : Area := ⟨0,64⟩
  let ⟨room⟩ ← FileReading.verified (head.stop ≤ src.size)
  let old := Fit.projected src ws head
  have h := Fit.window src ws head room
  let ⟨(),ok⟩ ← Wheel.acquire (check old)
  let ⟨t,rows⟩ ← Wheel.projectedTable src ws old true (extent_eq src ws)
  return ⟨t,by simpa [Section.rows,show (emit src ws).extract 0 64 = old from h,ok,bind,Except.bind] using rows⟩

/-- This is the file origin elected by the ordinary mapped-note reader on each page size. -/
def origin (n : Nat) (ps : Array Entry) (p : Entry) (page : Nat) :=
  ps.findSome? fun l =>
    let off := p.va+l.file.pos-l.va
    if l.kind == 1 && p.va+l.file.pos ≥ l.va && off+p.file.len ≤ n &&
        filePagesWith ps page (fun flags => flags &&& 4 != 0) off p.va p.file.len then some off else none

private theorem uniform {g : α → Except String β} {xs : List α} {v}
    (h : ∀ x ∈ xs, g x = .ok v) : xs.mapM g = .ok (List.replicate xs.length v) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [h x (by simp),ih (fun i hi => h i (by simp [hi])),List.replicate_succ,bind,Except.bind,pure,Except.pure]

/-- The source and its proposed assignments predict the carrier's physical and effective bytes. -/
private def observed (v : Option α) : Option {a // v = some a} :=
  match v with
  | none => none
  | some a => some ⟨a,rfl⟩

def carrier (src body : ByteArray) (pos base : Nat) (later : Writes) :
    let out := emit src ((pos,body)::later)
    Option (PLift (∃ pt ps p, Section.rows out true = .ok (pt,ps) ∧
      ps.find? (·.base == base) = some p ∧ p.file.bytes out = body ∧
      mappedNotes out ps p = .ok (List.replicate (pageSizes.filter (compatible ps)).length body))) := do
  let ws := (pos,body)::later
  let ⟨(pt,ps),hp⟩ ← directory src ws
  let ⟨p,found⟩ ← observed (ps.find? (·.base == base))
  let worlds := pageSizes.filter (compatible ps)
  let ⟨fit,clear,starts,length,same,hasPages,positions⟩ ← FileReading.verified (
    pos+body.size ≤ src.size ∧ (∀ w ∈ later, pos+body.size ≤ w.1 ∨ w.1+w.2.size ≤ pos) ∧
    p.file.pos = pos ∧ p.file.len = body.size ∧ p.file.len == p.extent ∧ worlds.isEmpty = false ∧
    worlds.all (fun page => origin (extent src.size ws) ps p page == some p.file.pos))
  have held : p.file.bytes (emit src ws) = body := by
    simpa only [Area.bytes,Area.stop,starts,length,ws] using installed src body pos later fit clear
  return ⟨pt,ps,p,hp,found,held,by
    change (pageSizes.filter (compatible ps)).isEmpty = false at hasPages
    simp only [mappedNotes,same,hasPages,Bool.false_eq_true,↓reduceIte]
    apply uniform
    intro page member
    have loc := eq_of_beq (List.all_eq_true.mp positions page member)
    change (do let some atFile := origin (emit src ws).size ps p page | throw "unmapped runtime note"
               return (emit src ws).extract atFile (atFile+p.file.len) : Except String ByteArray) = _
    rw [extent_eq,loc]
    exact congrArg Except.ok held⟩
end TailRead
#print axioms TailRead.carrier
