import WheelDirectory
open Editor Header Dynamic Acquisition FileReading
open private openDirectory from Editor.Header
open private Image Image.strtab geometryQuery image from Editor.Dynamic
open private equalSize from WheelDirectory
namespace Wheel

theorem sparse_complete (src : ByteArray) (ws : Writes) (q : Query α)
    (bounds : ∀ a ∈ q.spans (emit src ws), a.stop ≤ src.size) : (sparse src ws q).isSome := by
  induction q with
  | done => rfl
  | bytes a k ih =>
    have room := bounds a (by simp [Query.spans])
    have tail := ih (a.bytes (emit src ws)) (fun b h => bounds b (List.mem_cons_of_mem _ h))
    rw [Fit.window src ws a room] at tail
    unfold sparse
    simp only [verified,dite_eq_left room,bind,Option.bind]
    cases h : sparse src ws (k (Fit.projected src ws a)) <;> simp_all

theorem table_complete (src : ByteArray) (ws : Writes) (head : ByteArray) (p : Bool)
    (size : (emit src ws).size = src.size) (h : table (emit src ws) head p = .ok rows) :
    (projectedTable src ws head p size).isSome := by
  obtain ⟨t,ht⟩ : ∃ t, tableSpec head p = .ok t := by
    cases eq : tableSpec head p with
    | ok t => exact ⟨t,rfl⟩
    | error msg => simp [table,eq,bind,Except.bind] at h
  simp only [table,ht,size,bind,Except.bind] at h
  split at h
  next good =>
    simp only [Bool.and_eq_true_iff,decide_eq_true_eq] at good
    obtain ⟨⟨stride,count⟩,room⟩ := good
    have win := Fit.window src ws ⟨t.pos,t.stride*t.count⟩ room
    change (emit src ws).extract t.pos (t.pos+t.stride*t.count) = _ at win
    rw [win] at h
    simp only [projectedTable,acquire,witness_ok ht,Except.toOption,bind,Option.bind,
      verified,dite_eq_left stride,dite_eq_left count,dite_eq_left room,witness_ok h,pure]
    rfl
  next => contradiction
theorem prediction_complete (src : ByteArray) (ws : Writes) (tables : Section.Table × Section.Table)
    (bounded : ∀ w ∈ ws, w.1+w.2.size ≤ src.size) (room : 64 ≤ src.size)
    (fixed : preserves src [⟨0,64⟩] ws = true)
    (dir : readDirectory (emit src ws) = .ok tables)
    (good : (geometryQuery tables).run.run (emit src ws) = .ok g)
    (fits : (Image.strtab g).file.stop ≤ src.size)
    (bounds : ∀ a ∈ (geometryQuery tables).run.spans (emit src ws), a.stop ≤ src.size) :
    (predicted src ws).isSome := by
  let head := (⟨0,64⟩ : Area).bytes src
  have frame := OldStorage.emit_keeps src ws [⟨0,64⟩] ⟨0,64⟩ fixed (by simp) room
  change (emit src ws).extract 0 64 = head at frame
  have ds : (do Header.check head
                return (← table (emit src ws) head true, ← table (emit src ws) head false)) = .ok tables := by
    simpa only [readDirectory,openDirectory,frame,Bool.false_and,Bool.false_eq_true,ite_false,bind_pure_comp] using dir
  obtain ⟨chk,ph,sh⟩ : Header.check head = .ok () ∧ table (emit src ws) head true = .ok tables.1 ∧
      table (emit src ws) head false = .ok tables.2 := by
    cases a : Header.check head <;> cases b : table (emit src ws) head true <;>
      cases c : table (emit src ws) head false <;> simp_all [bind,Except.bind,pure,Except.pure] <;> cases ds <;> simp
  have size := equalSize src ws bounded
  obtain ⟨p,ep⟩ := Option.isSome_iff_exists.mp (table_complete src ws head true size ph)
  obtain ⟨s,es⟩ := Option.isSome_iff_exists.mp (table_complete src ws head false size sh)
  obtain ⟨p,wp⟩ := p; obtain ⟨s,wh⟩ := s
  cases Except.ok.inj (wp.symm.trans ph)
  cases Except.ok.inj (wh.symm.trans sh)
  obtain ⟨v,ev⟩ := Option.isSome_iff_exists.mp (sparse_complete src ws (geometryQuery tables).run bounds)
  obtain ⟨v,hv⟩ := v; cases hv.symm.trans good
  have verifiedOf (p : Prop) [Decidable p] (h : p) : verified p = some ⟨h⟩ := by simp [verified,h]
  have acquired {α : Type} {a : Except String α} {x} (h : a = .ok x) : acquire a = some ⟨x,h⟩ := by
    simp [acquire,witness_ok h,Except.toOption]
  delta predicted
  rw [verifiedOf _ bounded]; dsimp only [bind,Option.bind]
  rw [verifiedOf _ room]; dsimp only
  rw [verifiedOf _ fixed]; dsimp only
  rw [acquired chk]; dsimp only
  rw [ep]; dsimp only
  rw [es]; dsimp only
  rw [ev]; dsimp only
  rw [verifiedOf _ fits]; rfl
end Wheel
