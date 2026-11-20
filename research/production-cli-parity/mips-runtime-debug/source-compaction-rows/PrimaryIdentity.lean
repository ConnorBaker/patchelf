import Patchelf.Elf.MipsRuntime

namespace Patchelf.Elf.ClassView.MipsRemoval

private theorem count_range (n : Nat) (a : α) (step : Nat → MProd Nat α → Except String (ForInStep (MProd Nat α)))
    (ok : ∀ i < n, step i ⟨i,a⟩ = .ok (.yield ⟨i+1,a⟩)) :
    forIn [:n] ⟨0,a⟩ step = .ok ⟨n,a⟩ := by
  have go (i k : Nat) (bound : i+k=n) :
      forIn (List.range' i k) ⟨i,a⟩ step = .ok ⟨n,a⟩ := by
    induction k generalizing i with
    | zero => simp at bound; subst n; rfl
    | succ k ih =>
      rw [List.range'_succ,List.forIn_cons,ok i (by omega)]
      exact ih _ (by omega)
  simpa [Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size] using go 0 n (by omega)

structure Primary (src : ByteArray) (name : ByteArray) where
  v : View
  dyn : Section
  pool : Section
  refs : Array (Nat × ByteArray)
  rows : Array (Nat × Nat)
  header : view src = .ok v
  dynamic : v.section src ".dynamic" = .ok dyn
  strings : v.section src ".dynstr" = .ok pool
  linked : v.dynamicStrings src = .ok refs
  runtime : runtimeStrings v src = .ok refs
  parsed : v.format.rows src dyn.file = .ok rows
  absent : ∀ i : Fin rows.size, rows[i].1 = 1 →
    ∃ text, (StringTable.mk (pool.file.bytes src)).lookup rows[i].2 = some text ∧ text ≠ name

local instance : LawfulBEq ByteArray where
  rfl := by intro a; change (a.data == a.data) = true; exact BEq.rfl
  eq_of_beq := by
    intro a b h
    change (a.data == b.data) = true at h
    cases a with | mk a => cases b with | mk b => exact congrArg ByteArray.mk (eq_of_beq h)
theorem Primary.identity (p : Primary src name) :
    removeDynamicStringsBytes src [name] false = .ok src := by
  have unit {α β : Type} (x : Except String α) (fn : α → Except String β) (a : α) (h : x = .ok a) : (x >>= fn) = fn a := by rw [h];rfl
  have yes : need (p.refs == p.refs) "source runtime string meanings differ" = .ok () := by simp [need,Pure.pure,Except.pure]
  unfold removeDynamicStringsBytes
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, pure_bind]
  rw [unit _ _ _ p.header, unit _ _ _ p.dynamic, unit _ _ _ p.strings,
    unit _ _ _ p.linked, unit _ _ _ p.runtime, unit _ _ _ yes, unit _ _ _ p.parsed]
  rw [count_range]
  · change (if p.rows.size == p.rows.size then pure src else _) = _
    simp [Pure.pure,Except.pure]
  · intro i hi
    rw [getElem?_pos p.rows i hi]
    rcases h : p.rows[i] with ⟨tag,value⟩
    by_cases ht : tag = 1
    · obtain ⟨text,found,other⟩ := p.absent ⟨i,hi⟩ (by simpa [h] using ht)
      simp only [Fin.getElem_fin, h] at found
      simp [ht,found,other,Pure.pure,Except.pure]
    · simp [ht,Pure.pure,Except.pure]

private def observed (x : Except String α) : Except String {a // x = .ok a} :=
  match x with
  | .ok a => .ok ⟨a,rfl⟩
  | .error e => .error e

def Primary.capture (src name : ByteArray) : Except String (Primary src name) := do
  let ⟨v,header⟩ ← observed (view src)
  let ⟨dyn,dynamic⟩ ← observed (v.section src ".dynamic")
  let ⟨pool,strings⟩ ← observed (v.section src ".dynstr")
  let ⟨refs,linked⟩ ← observed (v.dynamicStrings src)
  let ⟨actual,runtime⟩ ← observed (runtimeStrings v src)
  let ⟨rows,parsed⟩ ← observed (v.format.rows src dyn.file)
  if same : actual == refs then
    let table : StringTable := ⟨pool.file.bytes src⟩
    if clear : ∀ i : Fin rows.size, rows[i].1 = 1 →
        (table.lookup rows[i].2).any (· != name) = true then
      return ⟨v,dyn,pool,refs,rows,header,dynamic,strings,linked,eq_of_beq same ▸ runtime,parsed,by
        intro i one
        have pass : (table.lookup rows[i].2).any (· != name) = true := clear i one
        cases e : table.lookup rows[i].2 with
        | none => rw [e] at pass; contradiction
        | some text => exact ⟨text,rfl,by rw [e] at pass; exact bne_iff_ne.mp pass⟩⟩
  throw "requested name is present or nominal string views disagree"
end Patchelf.Elf.ClassView.MipsRemoval
