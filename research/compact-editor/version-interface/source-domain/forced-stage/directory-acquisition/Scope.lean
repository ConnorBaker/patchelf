import WheelDirectory
open Editor Header Dynamic Acquisition
open private Image image imageQuery geometryQuery Image.mk Image.strtab Image.ss Image.ps Image.metadata Image.load
  Image.pool Image.dynamic Image.pointer Image.length Image.active from Editor.Dynamic
namespace Comparison
def project (src : ByteArray) (ws : Writes) : Query α → Option α
  | .done x => some x
  | .bytes a k => if a.stop ≤ src.size then project src ws (k (Fit.projected src ws a)) else none

theorem sparse_eq (src : ByteArray) (ws : Writes) (q : Query α) :
    (Wheel.sparse src ws q).map (·.1) = project src ws q := by
  induction q with
  | done => rfl
  | bytes a k ih =>
    by_cases h : a.stop ≤ src.size
    · simp only [Wheel.sparse,FileReading.verified,h,↓reduceDIte,project,↓reduceIte]
      rw [← ih]; cases Wheel.sparse src ws (k (Fit.projected src ws a)) <;> rfl
    · simp [Wheel.sparse,FileReading.verified,h,project]

private theorem projectBind (src : ByteArray) (ws : Writes) (q : Query α) (k : α → Query β) :
    project src ws (q >>= k) = (project src ws q).bind (fun x => project src ws (k x)) := by
  induction q with
  | done => rfl
  | bytes a next ih =>
    by_cases h : a.stop ≤ src.size <;> simp [bind,Query.bind,project,h]
    exact ih _

def accept (src : ByteArray) (ws : Writes) (x : Reading α) := (project src ws x.run).bind Except.toOption

theorem acceptBind (src : ByteArray) (ws : Writes) (x : Reading α) (k : α → Reading β) :
    accept src ws (x >>= k) = (accept src ws x).bind (fun a => accept src ws (k a)) := by
  simp only [accept,ExceptT.run_bind,projectBind,Option.bind_assoc]
  cases project src ws x.run with
  | none => rfl
  | some e => cases e <;> rfl

theorem acceptPure (src : ByteArray) (ws : Writes) (x : α) : accept src ws (pure x) = some x := rfl
theorem acceptLift (src : ByteArray) (ws : Writes) (e : Except String α) :
    accept src ws (liftM e : Reading α) = e.toOption := by cases e <;> rfl
theorem acceptFetch (src : ByteArray) (ws : Writes) (a : Area) : accept src ws (fetch a) =
    if a.stop ≤ src.size then some (Fit.projected src ws a) else none := by
  by_cases h : a.stop ≤ src.size <;> simp [accept,fetch,project,h,Except.toOption]

theorem acceptThrow (src : ByteArray) (ws : Writes) (s : String) :
    accept src ws (throw s : Reading α) = none := rfl

def oldTable (src : ByteArray) (ws : Writes) (head : ByteArray) (p : Bool) : Option (Area × Array Entry) := do
  let f := format head
  let t ← (tableSpec head p).toOption
  guard (t.stride == f.stride p)
  guard (0 < t.count)
  guard (t.pos+t.stride*t.count ≤ src.size)
  (entries f src.size p t (Fit.projected src ws ⟨t.pos,t.stride*t.count⟩)).toOption

theorem tableCases (src : ByteArray) (ws : Writes) (head : ByteArray) (p : Bool) :
    accept src ws (tableQuery src.size head p) = oldTable src ws head p := by
  simp only [tableQuery,oldTable,acceptBind,acceptLift]
  cases h : tableSpec head p with
  | error => rfl
  | ok t =>
    dsimp [Except.toOption]
    cases h₁ : t.stride == (format head).stride p <;> by_cases h₂ : 0 < t.count <;>
      by_cases h₃ : t.pos+t.stride*t.count ≤ src.size <;>
      simp [h₂,h₃,Area.stop,acceptBind,acceptLift,acceptFetch,acceptThrow,guard]
    all_goals rfl

/-- Raw source acquisition after the original header license has succeeded. -/
def oldAreas (src : ByteArray) (ws : Writes) : Option Image := do
  let head := (Area.mk 0 64).bytes src
  let _ ← (Header.check head).toOption
  let ph ← oldTable src ws head true
  let sh ← oldTable src ws head false
  let g ← accept src ws (geometryQuery (ph,sh))
  let a := (Image.strtab g).file
  guard (a.stop ≤ src.size)
  return Image.mk (Image.ss g) (Image.ps g) (Image.metadata g) (Image.strtab g) (Image.load g) (Image.dynamic g) (Image.pointer g) (Image.length g) (Image.active g) (Fit.projected src ws a)

theorem licensedImage (src : ByteArray) (ws : Writes) (room : 64 ≤ src.size)
    (kept : preserves src [⟨0,64⟩] ws = true) :
    accept src ws (imageQuery src.size) = oldAreas src ws := by
  let h : Area := ⟨0,64⟩
  have fresh := OldStorage.emit_keeps src ws [h] h kept (by simp) room
  have head : Fit.projected src ws h = h.bytes src := (Fit.window src ws h room).symm.trans fresh
  have readHead : accept src ws (fetch h) = some (h.bytes src) := by
    rw [acceptFetch,ite_eq_left_iff.mpr (fun away => (away (show h.stop ≤ src.size from room)).elim),head]
  have dir : accept src ws (directoryQuery src.size false) = (do
      let _ ← (Header.check (h.bytes src)).toOption
      let ph ← oldTable src ws (h.bytes src) true
      let sh ← oldTable src ws (h.bytes src) false
      return (ph,sh)) := by
    rw [directoryQuery,acceptBind,readHead]
    simp only [Option.bind_some,acceptBind,acceptLift,Bool.false_and,Bool.false_eq_true,↓reduceIte,
      tableCases,acceptPure]
    rfl
  rw [imageQuery,acceptBind,dir]
  simp only [oldAreas,h,bind,Option.bind_assoc]
  apply congrArg (Option.bind ((Header.check ((Area.mk 0 64).bytes src)).toOption))
  funext u
  apply congrArg (Option.bind (oldTable src ws ((Area.mk 0 64).bytes src) true))
  funext ph
  apply congrArg (Option.bind (oldTable src ws ((Area.mk 0 64).bytes src) false))
  funext sh
  simp only [pure,Option.bind_some]
  refine (acceptBind src ws (geometryQuery (ph,sh)) (fun g => do
    let pool ← fetch (Image.strtab g).file
    pure (Image.mk (Image.ss g) (Image.ps g) (Image.metadata g) (Image.strtab g) (Image.load g)
      (Image.dynamic g) (Image.pointer g) (Image.length g) (Image.active g) pool))).trans ?_
  apply congrArg (Option.bind (accept src ws (geometryQuery (ph,sh))))
  funext g
  simp only [acceptBind,acceptFetch,acceptPure]
  by_cases fit : (Image.strtab g).file.stop ≤ src.size <;> simp [fit,guard] <;> rfl

private theorem yes (p : Prop) [Decidable p] (h : p) : FileReading.verified p = some ⟨h⟩ := by
  simp [FileReading.verified,h]
private theorem no (p : Prop) [Decidable p] (h : ¬ p) : FileReading.verified p = none := by
  simp [FileReading.verified,h]

/-- The actual new dependent chooser yields precisely the old source-window result. -/
theorem predictedSource (src : ByteArray) (ws : Writes) :
    (Wheel.predicted src ws).map Subtype.val =
      if (∀ w ∈ ws, w.1 + w.2.size ≤ src.size) ∧ 64 ≤ src.size ∧ preserves src [⟨0,64⟩] ws = true
      then oldAreas src ws else none := by
  by_cases hb : ∀ w ∈ ws, w.1 + w.2.size ≤ src.size
  · by_cases hh : 64 ≤ src.size ∧ preserves src [⟨0,64⟩] ws = true
    · rw [ite_eq_left_iff.mpr (fun x => (x ⟨hb,hh⟩).elim),←licensedImage src ws hh.1 hh.2]
      unfold Wheel.predicted
      rw [yes _ hb, yes _ hh]
      unfold accept
      rw [←sparse_eq]
      cases ha : Wheel.sparse src ws (imageQuery src.size).run with
      | none => rfl
      | some r => rcases r with ⟨(_|_),_⟩ <;> rfl
    · rw [ite_eq_right_iff.mpr (fun x => (hh x.2).elim)]
      unfold Wheel.predicted
      rw [yes _ hb,no _ hh]
      rfl
  · rw [ite_eq_right_iff.mpr (fun x => (hb x.1).elim)]
    unfold Wheel.predicted
    rw [no _ hb]
    rfl

-- Checked raw equations for all files, including the order and text of refusals.

theorem table_eval (b head : ByteArray) (program : Bool) : table b head program = (do
    let f := format head
    let t ← tableSpec head program
    unless t.stride == f.stride program && t.count > 0 && t.pos+t.stride*t.count ≤ b.size do
      throw "unsupported ELF table"
    entries f b.size program t (b.extract t.pos (t.pos+t.stride*t.count))) := by
  simp only [table,tableQuery,evalBind,evalLift]
  cases spec : tableSpec head program with
  | error => rfl
  | ok t =>
    simp only [ok_bind]
    split <;> simp only [evalBind,evalFetch,ok_bind,evalLift] <;> rfl

open private openDirectory from Editor.Header
theorem directory_eval (b : ByteArray) (editing : Bool) :
    openDirectory b editing = (do
      let head := b.extract 0 64
      check head
      if editing && !editFormat head then throw "dynamic editing requires little-endian ELF64"
      return (← table b head true, ← table b head false)) := by
  have win : (Area.mk 0 64).bytes b = b.extract 0 64 := rfl
  cases mask : editing && !editFormat (b.extract 0 64) <;>
    simp only [openDirectory,directoryQuery,evalBind,evalFetch,evalLift,evalPure,win,ok_bind,mask,
      Bool.false_eq_true,↓reduceIte,table] <;> rfl

end Comparison
