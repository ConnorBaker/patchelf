import FixedOrigin
open Editor Header Dynamic
namespace FixedOrigin

private theorem scanTags (f : Format) (a b : ByteArray) (n m i : Nat) (pre pre' old fresh : List WordRow)
    (samePre : pre.map Prod.fst = pre'.map Prod.fst)
    (oldRead : scanWords f a n i pre = .ok old) (newRead : scanWords f b m i pre' = .ok fresh)
    (same : ∀ j, i ≤ j → j < i+n → j < i+m → ∀ x y : WordRow,
      cellAt f a j = .ok x → cellAt f b j = .ok y → x.1 = y.1) :
    old.map Prod.fst = fresh.map Prod.fst := by
  induction n generalizing m i pre pre' with
  | zero => simp [scanWords] at oldRead
  | succ n ih =>
    cases m with
    | zero => simp [scanWords] at newRead
    | succ m =>
      rw [scanWords] at oldRead newRead
      cases hx : cellAt f a i with
      | error _ => simp [hx,bind,Except.bind] at oldRead
      | ok x =>
        cases hy : cellAt f b i with
        | error _ => simp [hy,bind,Except.bind] at newRead
        | ok y =>
          have tags := same i (by omega) (by omega) (by omega) x y hx hy
          simp only [hx,hy,bind,Except.bind,← tags] at oldRead newRead
          by_cases stop : x.1 == 0
          · simp [stop,pure,Except.pure] at oldRead newRead
            rw [← oldRead,← newRead]; simp [List.map_reverse,samePre,tags]
          · simp only [stop] at oldRead newRead
            apply ih m (i+1) (x::pre) (y::pre') (by simp [samePre,tags]) oldRead newRead
            intro j h₁ h₂ h₃; exact same j (by omega) (by omega) (by omega)

def tagWord (f : Format) (file : ByteArray) (pos j : Nat) :=
  f.read (file.extract (pos+j*(2*f.width)) (pos+(j+1)*(2*f.width))) 0 f.width

private theorem tag_of_cell (f : Format) (file : ByteArray) (pos n j : Nat) (r : WordRow)
    (bound : j < n)
    (got : cellAt f (file.extract pos (pos+n*(2*f.width))) j = .ok r) :
    tagWord f file pos j = .ok r.1 := by
  simp only [cellAt,ByteArray.extract_extract,Nat.min_eq_left
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ bound) pos)] at got
  unfold tagWord
  generalize f.read _ 0 f.width = tag at got ⊢
  cases tag with
  | error _ => simp [bind,Except.bind] at got
  | ok t =>
    simp only [bind,Except.bind] at got
    generalize f.read _ f.width f.width = value at got
    cases value <;> simp_all [pure,Except.pure] <;> subst r <;> rfl

/-- Preserving only the on-disk tag words at original addresses still fixes
    every successfully re-elected tag, even if all operands and capacity change. -/
theorem retainedTags (src out : ByteArray) (pos n m : Nat) (s : Section.Site) (t : Section.Table)
    (old fresh : List WordRow) (f : Format) (oldFmt : format src = f) (fmt : format out = f)
    (site : prefixSite out = .ok (s,t)) (start : s.entry.file.pos = pos)
    (length : s.entry.file.len = m*(2*f.width)) (extent : s.entry.file.stop ≤ out.size)
    (oldFit : pos+n*(2*f.width) ≤ src.size)
    (read : wordsIn (format src) (src.extract pos (pos+n*(2*f.width))) = .ok old)
    (same : ∀ j < n, tagWord f src pos j = tagWord f out pos j)
    (got : prefixWords out = .ok fresh) : old.map Prod.fst = fresh.map Prod.fst := by
  rw [oldFmt,sliceScan _ _ _ _ oldFit] at read
  rw [electedScan _ _ _ _ _ _ fmt site start length extent] at got
  apply scanTags _ _ _ _ _ _ _ _ _ _ rfl read got
  simp only [Nat.zero_add]
  intro j _ hj hk x y hx hy
  exact Except.ok.inj ((tag_of_cell _ _ _ _ _ _ hj hx).symm.trans
    ((same _ hj).trans (tag_of_cell _ _ _ _ _ _ hk hy)))
end FixedOrigin
