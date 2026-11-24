import Worlds
import Editor.Section

namespace Editor.Header
private theorem read_base {f size program base b off p} (h : readEntry f size program base b off = .ok p) : p.base = base := by
  simp only [readEntry,entryOf,bind,Except.bind,pure,Except.pure] at h
  repeat' first | (split at h <;> first | contradiction | skip)
  all_goals cases h <;> rfl

private theorem bases {α β} {f : α → Except String β} (ix : α → Nat) (tag : β → Nat)
    (h : ∀ i b, f i = .ok b → tag b = ix i)
    {ns bs : List _} (out : ns.mapM f = .ok bs) : bs.map tag = ns.map ix := by
  induction ns generalizing bs with
  | nil => cases out; rfl
  | cons n tail ih =>
    simp only [List.mapM_cons] at out
    cases e : f n with
    | error err => simp [e,bind,Except.bind] at out
    | ok x =>
      cases t : tail.mapM f with
      | error err => simp [e,t,bind,Except.bind] at out
      | ok xs =>
        have done : x::xs = bs := by simpa [e,t,bind,Except.bind,pure,Except.pure] using out
        rw [←done,List.map_cons,List.map_cons,h n x e,ih t]

theorem parsedBases {f sz spec b a ps} (h : entries f sz true spec b = .ok (a,ps)) :
    ps.toList.map Entry.base = (List.range spec.count).map fun i => spec.pos+i*spec.stride := by
  simp [entries,List.range_eq_range',bind_pure_comp] at h ⊢
  cases e : (List.range' 0 spec.count).mapM
      (fun i => readEntry f sz true (spec.pos+i*spec.stride) b (i*spec.stride)) with
  | error err => rw [e] at h; contradiction
  | ok xs =>
    rw [e] at h
    cases h
    simpa using bases (fun i => spec.pos+i*spec.stride) Entry.base (fun _ _ h => read_base h) e

theorem distinctBases {src head area ps} (read : table src head true = .ok (area,ps)) :
    (ps.toList.map Entry.base).Nodup := by
  unfold table at read
  cases e : tableSpec head true with
  | error err => simp [e,bind,Except.bind] at read
  | ok spec =>
    simp only [e,bind,Except.bind] at read
    split at read
    · rename_i size
      have stride : spec.stride ≠ 0 := by
        simp [Format.stride,Format.pick] at size
        split at size <;> omega
      rw [parsedBases read,List.Nodup,List.pairwise_map]
      exact List.nodup_range.imp (fun ne eq => ne ((Nat.mul_left_inj stride).mp (Nat.add_left_cancel eq)))
    · contradiction
end Editor.Header
