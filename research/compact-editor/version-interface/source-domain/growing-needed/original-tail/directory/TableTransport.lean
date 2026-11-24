import GrowthShape
import Win
open Editor Header FileReading Dynamic
namespace TableTransport

private theorem bind_sim (e₁ e₂ : Except String α) (f g : α → Except String β) (r : β)
    (h : e₁ >>= f = .ok r) (v : ∀ x, e₁ = .ok x → e₂ = .ok x)
    (k : ∀ x, f x = .ok r → g x = .ok r) : e₂ >>= g = .ok r := by
  cases e₁ <;> simp_all [bind,Except.bind] <;> grind

abbrev EntryWord := Nat → Nat → (Entry → Nat) → Except String Nat

theorem entry_sim (f : Format) (a b : EntryWord) (size base : Nat) (p : Bool) (r : Entry)
    (hr : entryOf f size p base a = .ok r) (map : ∀ o w q v, a o w q = .ok v → b o w q = .ok v) :
    entryOf f size p base b = .ok r := by
  cases p <;> unfold entryOf at hr ⊢ <;> simp only [↓reduceIte,Bool.false_eq_true] at hr ⊢
  all_goals
    repeat' first
      | exact hr
      | apply bind_sim _ _ _ _ _ hr (fun _ => id); intro _ hr
      | apply bind_sim _ _ _ _ _ hr (map _ _ _); intro _ hr
      | split at hr <;> rename_i h <;> simp only [h,↓reduceIte] <;> assumption
      | split at hr <;> rename_i h <;> simp only [h,↓reduceIte]

abbrev tableBytes (b : ByteArray) (t : TableSpec) := b.extract t.pos (t.pos+t.stride*t.count)

private def scalar (src : ByteArray) (ws : Writes) (f : Format) (t : TableSpec)
    (k w n : Nat) : Option (PLift (f.read (tableBytes (emit src ws) t) k w = .ok n)) := do
  let ⟨room,inside⟩ ← verified (t.pos+t.stride*t.count ≤ src.size ∧ k+w ≤ t.stride*t.count)
  let a : Area := ⟨t.pos+k,w⟩
  let codec : Format := ⟨w == 8,f.big⟩
  let ⟨width,fits⟩ ← verified (codec.width = w ∧ n < 256^codec.width)
  let ⟨exactBytes⟩ ← TailGrowth.keptOrAssigned src ws a.pos (codec.encode n codec.width)
  have decoded := TailGrowth.wordValue codec n fits
  have bound := Nat.le_trans room (Fit.emit_grows src ws)
  return ⟨by
    rw [encode_size,width] at exactBytes
    rw [width] at decoded
    unfold Format.read at *
    rw [word_window _ _ _ (by simp [tableBytes,ByteArray.size_extract,Nat.min_eq_left bound]; exact inside)]
    simp only [tableBytes,ByteArray.extract_extract,Nat.min_eq_left (by omega : t.pos+(k+w) ≤ t.pos+t.stride*t.count)]
    simpa [a,Area.bytes,Area.stop,Nat.add_assoc,←exactBytes,codec] using decoded⟩

deriving instance DecidableEq for Area
deriving instance DecidableEq for Entry

private def row (src : ByteArray) (ws : Writes) (f : Format) (size : Nat) (p : Bool)
    (t : TableSpec) (i : Nat) (e : Entry) :
    Option (PLift (readEntry f size p (t.pos+i*t.stride) (tableBytes (emit src ws) t) (i*t.stride) = .ok e)) := do
  let q : EntryWord := fun o w proj => do
    let some _ := scalar src ws f t (i*t.stride+o) w (proj e) | throw "missing source field"
    return proj e
  let ⟨r,parsed⟩ ← (witness (entryOf f size p (t.pos+i*t.stride) q)).toOption
  let ⟨eq⟩ ← verified (r = e)
  return ⟨by
    rw [←eq]
    apply entry_sim _ _ _ _ _ _ _ parsed
    intro o w proj v h
    cases hs : scalar src ws f t (i*t.stride+o) w (proj e) with
    | none => simp [q,hs,throw] at h
    | some proof => simp [q,hs,pure,Except.pure] at h; exact h ▸ proof.down⟩

end TableTransport
