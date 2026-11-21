import Patchelf.Elf.ClassView
namespace Patchelf.Elf.ClassView

/-- A successful index query in the dynamic reader selects both physical fields at that ordinal. -/
theorem Format.row_at (f : Format) (src : ByteArray) (d : Span) {rows : Array (Nat × Nat)} (seen : f.rows src d required = .ok rows)
    (atRow : rows[i]? = some r) :
    r = (f.field src f.dynamic (d.pos+i*f.dynamic.size) .tag,
         f.field src f.dynamic (d.pos+i*f.dynamic.size) .value) := by
  let read := fun j => (f.field src f.dynamic (d.pos+j*f.dynamic.size) .tag,
                         f.field src f.dynamic (d.pos+j*f.dynamic.size) .value)
  let Good := fun (a : Array (Nat × Nat)) => ∀ j x, a[j]? = some x → x = read j
  let step := fun j (s : MProd (Option (Array (Nat × Nat))) (Array (Nat × Nat))) =>
    (if (read j).1 == 0 then pure (.done ⟨some s.snd,s.snd⟩)
     else pure (.yield ⟨none,s.snd.push (read j)⟩) : Except String (ForInStep (MProd (Option (Array (Nat × Nat))) (Array (Nat × Nat)))))
  let finish := fun (s : MProd (Option (Array (Nat × Nat))) (Array (Nat × Nat))) => match s.fst with
    | none => if required then Except.error "unterminated dynamic table" else Except.ok s.snd
    | some a => (Except.ok a : Except String (Array (Nat × Nat)))
  have scan (n j : Nat) (a : Array (Nat × Nat)) (len : a.size=j) (front : Good a)
      (ok : (forIn (List.range' j n) ⟨none,a⟩ step >>= finish) = .ok rows) : Good rows := by
    induction n generalizing a j with
    | zero =>
      simp [finish,bind,Except.bind,pure,Except.pure] at ok
      cases required <;> simp_all
    | succ n ih =>
      rw [List.range'_succ,List.forIn_cons] at ok
      dsimp [step] at ok
      split at ok
      · have eq : a = rows := Except.ok.inj ok
        exact eq ▸ front
      · apply ih (j+1) (a.push (read j)) (by simp [len]) _ ok
        intro k x hit
        rw [Array.getElem?_push] at hit
        split at hit
        · simp_all
        · exact front _ _ hit
  unfold Format.rows at seen
  dsimp only at seen
  by_cases enough : (d.within src.size && (!required || d.len % f.dynamic.size == 0)) = true
  · simp only [enough,if_true,pure_bind,Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,
      Nat.sub_zero,Nat.add_one_sub_one,Nat.div_one] at seen
    exact scan (d.len/f.dynamic.size) 0 #[] rfl (by simp [Good]) seen i r atRow
  · simp [enough,bind,Except.bind] at seen

theorem Format.row_value (f : Format) (src : ByteArray) (d : Span) {rows : Array (Nat × Nat)} (seen : f.rows src d=.ok rows)
    (atRow : rows[i]?=some r) : r.2=f.field src f.dynamic (d.pos+i*f.dynamic.size) .value :=
  congrArg Prod.snd (f.row_at src d seen atRow)

end Patchelf.Elf.ClassView
