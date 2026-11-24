import TableTransport
import TypedRows
import WheelDirectory
open Editor Header Dynamic FileReading
open private equalSize from WheelDirectory
open private openDirectory from Editor.Header
open private row from TableTransport
open private Image Image.load Image.strtab image from Editor.Dynamic
namespace TableTransport

private theorem mapped (xs : List α) (f : α → Except String β) (g : α → β)
    (h : ∀ i ∈ xs, f i = .ok (g i)) : xs.mapM f = .ok (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [List.mapM_cons,h x (by simp),ih (fun i hi => h i (by simp [hi])),bind,Except.bind,pure,Except.pure]

private theorem entriesOn (f : Format) (sz : Nat) (p : Bool) (t : TableSpec) (b : ByteArray)
    (es : Array Entry) (count : es.size = t.count)
    (h : ∀ i ∈ List.range t.count, readEntry f sz p (t.pos+i*t.stride) b (i*t.stride) =
      .ok (es.getD i ⟨0,0,⟨0,0⟩,0,0,0,0,0⟩)) :
    entries f sz p t b = .ok (⟨t.pos,t.stride*t.count⟩,es) := by
  let get i := es.getD i ⟨0,0,⟨0,0⟩,0,0,0,0,0⟩
  have same : ((List.range t.count).map get).toArray = es := by
    apply Array.ext
    · simp [count]
    · intro i hi he
      simp [get,Array.getD_eq_getD_getElem?,Array.getD_getElem?,he]
  have allRows := mapped _ _ get h
  simp [entries,List.range_eq_range',bind_pure_comp] at allRows ⊢
  rw [allRows]; change Except.ok (ε := String) (_,_) = Except.ok (_,_); simpa [List.range_eq_range'] using congrArg (fun a => Except.ok (ε := String) ((⟨t.pos,t.stride*t.count⟩ : Area),a)) same

abbrev Directory := (Area × Array Entry) × (Area × Array Entry)

def grow (load strtab : Entry) (n : Nat) (program : Bool) (e : Entry) : Entry :=
  let p := load.file.stop
  if program then
    if e.base == load.base then TypedRows.enlarge e (p+n) else e
  else if e.base == strtab.base then TypedRows.relocate e p p n else e

def proposal (v : Image) (n : Nat) (original : Directory) : Directory :=
  let update := grow (Image.load v) (Image.strtab v) n
  ((original.1.1,original.1.2.map (update true)),(original.2.1,original.2.2.map (update false)))

private def one (src : ByteArray) (ws : Writes) (p : Bool) (goal : Area × Array Entry)
    (same : (emit src ws).size = src.size) :
    Option (PLift (table (emit src ws) (src.extract 0 64) p = .ok goal)) := do
  let head := src.extract 0 64
  let f := format head
  let ⟨t,spec⟩ ← Wheel.acquire (tableSpec head p)
  let ⟨stride,count,room,span,number⟩ ← verified (t.stride = f.stride p ∧ 0 < t.count ∧
    t.pos+t.stride*t.count ≤ src.size ∧ goal.1 = ⟨t.pos,t.stride*t.count⟩ ∧ goal.2.size = t.count)
  let get i := goal.2.getD i ⟨0,0,⟨0,0⟩,0,0,0,0,0⟩
  let ⟨covered⟩ ← verified (∀ i ∈ List.range t.count, (row src ws f src.size p t i (get i)).isSome = true)
  have seen := entriesOn f src.size p t (tableBytes (emit src ws) t) goal.2 number
    (fun i hi => ((row src ws f src.size p t i (get i)).get (covered i hi)).down)
  return ⟨by
    simp only [table,spec,head,f] at *
    have room' := stride ▸ room
    simp [same,stride,count,tableBytes,bind,Except.bind,room'] at *
    simpa [←span] using seen⟩

/-- The source image and its original directories determine every returned row and its order. -/
def directories (src : ByteArray) (ws : Writes) (n : Nat) : Option (PLift (∃ v old,
    image src = .ok v ∧ readDirectory src = .ok old ∧ readDirectory (emit src ws) = .ok (proposal v n old))) := do
  let ⟨v,hv⟩ ← Wheel.acquire (image src)
  let ⟨old,was⟩ ← Wheel.acquire (readDirectory src)
  let target := proposal v n old
  let head : Area := ⟨0,64⟩
  let ⟨bound,fits,fixed⟩ ← verified ((∀ w ∈ ws, w.1+w.2.size ≤ src.size) ∧ head.stop ≤ src.size ∧
    preserves src [head] ws = true)
  have size := equalSize src ws bound
  have hh : (emit src ws).extract 0 64 = src.extract 0 64 := OldStorage.emit_keeps src ws [head] head fixed (by simp) fits
  let ⟨(),ok⟩ ← Wheel.acquire (Header.check (src.extract 0 64))
  let ⟨ps⟩ ← one src ws true target.1 size
  let ⟨ss⟩ ← one src ws false target.2 size
  return ⟨v,old,hv,was,by simp [readDirectory,openDirectory,hh,ok,ps,ss,bind,Except.bind,pure,Except.pure,target]⟩

end TableTransport
