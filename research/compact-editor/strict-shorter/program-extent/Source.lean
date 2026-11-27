import Retained
import Editor.Window

namespace Retained.Four
open Editor Editor.Header Editor.Interpreter
open ElfTheory ElfTheory.Coordinates
open private kernelPath from Editor.Interpreter

private abbrev original (src : ByteArray) : Vector UInt8 src.size := src.data.toVector
private abbrev output (src : ByteArray) (q : Request (Fin src.size) UInt8) : ByteArray :=
  ⟨(Vector.ofFn (update q (original src).get)).toArray⟩

/-- Every wanted value is assigned, or is the original value at an unassigned coordinate. -/
private def Paid (src : ByteArray) (q : Request (Fin src.size) UInt8) (a : Area) (b : ByteArray) :=
  b.size = a.len ∧ a.stop ≤ src.size ∧ ∀ j : Fin b.size,
    if h : a.pos+j.val < src.size then
      let i : Fin src.size := ⟨a.pos+j.val,h⟩
      (.inl i,b[j.val]) ∈ q ∨ (original src).get i = b[j.val] ∧ ∀ d ∈ q, d.1 ≠ .inl i
    else False
private instance (src : ByteArray) (q : Request (Fin src.size) UInt8) (a : Area) (b : ByteArray) :
    Decidable (Paid src q a b) := by unfold Paid; infer_instance

private theorem bytes_of_paid {src b : ByteArray} {q : Request (Fin src.size) UInt8} (ok : Consistent q) (paid : Paid src q a b) :
    a.bytes (output src q) = b := by
  obtain ⟨size, room, claims⟩ := paid
  have n : (output src q).size = src.size := Array.size_ofFn
  have stop : a.pos+a.len ≤ src.size := room
  apply ByteArray.ext_getElem (by simp [Area.bytes, Area.stop,n,ByteArray.size_extract,size]; omega)
  intro j h₁ h₂
  have within : a.pos+j < src.size := by omega
  let i : Fin src.size := ⟨a.pos+j,within⟩
  have g : (output src q)[a.pos+j] = update q (original src).get i :=
    Array.getElem_ofFn (h := by simpa [output] using within)
  simp only [Area.bytes,ByteArray.getElem_extract,g]
  have h := claims ⟨j,h₂⟩
  simp only [within, dite_true] at h
  rcases h with set | ⟨old,away⟩
  · exact (satisfies_update_iff q (original src).get).2 ok _ set
  · exact (unchanged q _ i (fun v mem => away _ mem rfl)).trans old

private abbrev observe (x : Option α) := MonadAttach.attach x
private def fromE (x : Except String α) : Option {v // x = .ok v} :=
  match x with | .error _ => none | .ok v => some ⟨v,rfl⟩

private def window (src : ByteArray) (q : Request (Fin src.size) UInt8) (ok : Consistent q)
    (a : Area) (b : ByteArray) : Option (PLift (a.bytes (output src q) = b)) :=
  if h : Paid src q a b then some ⟨bytes_of_paid ok h⟩ else none

/-- Decode exactly the one directory requested by Section.rows from the original
    header and the supplied local table bytes, preserving all validation failures. -/
private def directory {src : ByteArray} {q : Request (Fin src.size) UInt8} (ok : Consistent q)
    (head : ByteArray) (hd : (Area.mk 0 64).bytes (output src q) = head)
    (program : Bool) (raw : Area → ByteArray) :
    Option {t // rows (output src q) program = .ok t} := do
  let ⟨_,hc⟩ ← fromE (Header.check head)
  let ⟨t,ht⟩ ← fromE (tableSpec head program)
  let a : Area := ⟨t.pos,t.stride*t.count⟩
  let b := raw a
  let ⟨same⟩ ← window src q ok a b
  if bounds : t.stride == (format head).stride program && t.count > 0 && t.pos+t.stride*t.count ≤ src.size then
    let ⟨tab,decode⟩ ← fromE (entries (format head) src.size program t b)
    return ⟨tab,by
      have n : (output src q).size = src.size := Array.size_ofFn
      change (output src q).extract 0 64 = head at hd
      change (output src q).extract t.pos (t.pos+t.stride*t.count) = b at same
      change Header.check head = .ok () at hc
      simp [Section.rows,Header.table,View.read_source,View.source_size,hd,hc,ht,n,bounds,same,decode,
        bind,Except.bind]⟩
  else none

/-- Original-coordinate certificate for the changed arm. It interprets the amended
    SHT locally, including every row bound. The published file is never an input. -/
def certificate? (src path : ByteArray) (held : List Area := []) :
    Option (PLift (∃ out, Retained.set? src path held = some out ∧ Reads out path)) := do
  let ⟨keep,plan⟩ ← observe (source? src path held)
  let ⟨field,e⟩ ← observe (Interpreter.elect (original src))
  let ⟨ds,req⟩ ← observe (field.requirements path.data.toList)
  let q := ds ++ keep
  if ok : Consistent q ∧ Interpreter.Framed (original src) q then
    let read := window src q ok.1
    let head := src.extract 0 64
    let ⟨hd⟩ ← read ⟨0,64⟩ head
    let ⟨s,_⟩ ← fromE (site src)
    let f := format src
    let w := f.putWord s.entry.base (f.rowSize false) (path.size+1)
    let ⟨ps,progs⟩ ← directory ok.1 head hd true (·.bytes src)
    let ⟨ss,secs⟩ ← directory ok.1 head hd false fun a => emit (a.bytes src) [(w.1-a.pos,w.2)]
    let ⟨labels,lab⟩ ← fromE (Section.stringTable head ss.2)
    let ⟨labelsHeld⟩ ← read labels.file (labels.file.bytes src)
    let ⟨namedRow,row⟩ ← fromE (Section.Scope.lookup (ss.2,labels.file.bytes src) ".interp".toUTF8)
    let ⟨namedRaw⟩ ← read namedRow.file (path.push 0)
    let ⟨ph,program⟩ ← fromE (firstInterp ps)
    let ⟨pos,mapped⟩ ← fromE (mappedOffset ps ph)
    let old := ph.file.bytes src
    let tail := old.extract (path.size+1) old.size
    let expected := path.push 0 ++ tail
    let ⟨body⟩ ← read ph.file expected
    if g : pos = ph.file.pos ∧ 0 ∉ path.data ∧ 2 ≤ expected.size ∧ expected.size ≤ 4096 ∧
      expected.data.back? = some 0 ∧
      [named src,printName src,runtime src,mappedName src].all (·.toOption == some path) = false then
      let ⟨same,clean,lower,upper,last,changed⟩ := g
      let out := output src q
      have eq : Retained.set? src path held = some out := by
        have built := Interpreter.edit_of_source (original src) e req ok.1 ok.2
        change source? src path held = some keep at plan
        simp only [Retained.set?,changed,Bool.false_eq_true,ite_false,Retained.edit?,plan]
        change (Interpreter.edit? (original src) path.data.toList keep).bind _ = _
        rw [built]; rfl
      have newSite : site out = .ok ⟨ss,labels.file,namedRow⟩ := by
        change out.extract 0 64 = head at hd
        change Section.rows out false = .ok ss at secs
        change labels.file.bytes out = _ at labelsHeld
        change Section.site out _ = _
        simp only [Section.site,secs,hd,lab,labelsHeld,row,bind,Except.bind,pure,Except.pure]
      have cut : counted (path.push 0) = path := by
        simp only [counted,ByteArray.size_push,Nat.add_sub_cancel]
        rw [← ByteArray.append_toByteArray_singleton,ByteArray.extract_append]
        simp
      have seen : named out = .ok path := by simp [named,newSite,namedRaw,cut,out,bind,Except.bind,pure,Except.pure]
      have string : StringPool.lookup (path.push 0) 0 = .ok path := by
        simpa using StringPool.allocated .empty path clean
      have longer : StringPool.lookup expected 0 = .ok path := StringPool.retained _ _ string
      have kern : kernelPath expected = .ok path := by simp [kernelPath,lower,upper,last,longer]
      have ro : rows out true = .ok ps := progs
      have atPh : ph.file.bytes out = expected := body
      have atMap : (Area.mk pos ph.file.len).bytes out = expected := same ▸ atPh
      return ⟨out,eq,seen,by simp [printName,seen,bind,Except.bind,string],
        by simp [runtime,ro,program,bind,Except.bind,atPh,kern],
        by simp [mappedName,ro,program,mapped,bind,Except.bind,atMap,longer]⟩
    else none
  else none
end Retained.Four
