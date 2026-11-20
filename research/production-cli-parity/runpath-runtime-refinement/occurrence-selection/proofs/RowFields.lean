import Patchelf.Elf.ClassView

namespace Patchelf.Elf.ClassView
theorem Format.rows_field (f : Format) (bs : ByteArray) (span : Span) {rows : Array (Nat × Nat)}
    (read : f.rows bs span = .ok rows) {i : Nat} {row : Nat × Nat} (atRow : rows[i]? = some row) :
    (f.field bs f.dynamic (span.pos+i*f.dynamic.size) .tag,
     f.field bs f.dynamic (span.pos+i*f.dynamic.size) .value) = row := by
  let raw (j : Nat) := (f.field bs f.dynamic (span.pos+j*f.dynamic.size) .tag,
     f.field bs f.dynamic (span.pos+j*f.dynamic.size) .value)
  let step (j : Nat) (st : MProd (Option (Array (Nat × Nat))) (Array (Nat × Nat))) :
      Except String (ForInStep (MProd (Option (Array (Nat × Nat))) (Array (Nat × Nat)))) := if (raw j).1 == 0 then
        .ok (.done ⟨some st.snd,st.snd⟩) else .ok (.yield ⟨none,st.snd.push (raw j)⟩)
  let finish (st : MProd (Option (Array (Nat × Nat))) (Array (Nat × Nat))) :
      Except String (Array (Nat × Nat)) := match st.fst with
        | none => throw "unterminated dynamic table"
        | some rs => pure rs
  have loop (n j : Nat) (prev : Array (Nat × Nat)) (length : prev.size = j)
      (good : ∀ k r, prev[k]? = some r → raw k = r)
      (run : (forIn (List.range' j n) ⟨none,prev⟩ step >>= finish) = .ok rows) : raw i = row := by
    induction n generalizing j prev with
    | zero => contradiction
    | succ n ih =>
      rw [List.range'_succ,List.forIn_cons] at run
      by_cases zero : ((raw j).1 == 0) = true
      · simp only [step,zero,ite_true,Bind.bind,Except.bind,pure,Except.pure,finish,Except.ok.injEq] at run
        exact good i row (run.symm ▸ atRow)
      · simp only [step,zero,Bind.bind,Except.bind] at run
        apply ih (j+1) (prev.push (raw j)) (by simp [length]) _ run
        intro k r get
        by_cases end_ : k = prev.size
        · subst k; simp only [Array.getElem?_push,ite_true,Option.some.injEq] at get; simpa only [length] using get
        · apply good k r
          simpa [Array.getElem?_push, end_] using get
  unfold Format.rows at read
  dsimp only at read
  split at read
  · simp only [pure_bind] at read
    rw [Std.Legacy.Range.forIn_eq_forIn_range'] at read
    apply loop (span.len / f.dynamic.size) 0 #[] rfl (by simp)
    simpa only [Std.Legacy.Range.size, Nat.sub_zero,Nat.add_one_sub_one,Nat.div_one] using read
  · contradiction
end Patchelf.Elf.ClassView
