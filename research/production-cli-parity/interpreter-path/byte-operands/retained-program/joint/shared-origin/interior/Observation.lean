import Patchelf.Elf.StackPlacement
namespace Patchelf.Elf.ClassView
private theorem array_beq (a b : ByteArray) : (a == b) = true ↔ a = b := by
  cases a with | mk x =>
    cases b with | mk y =>
      change (x == y) = true ↔ ByteArray.mk x = ByteArray.mk y
      rw [beq_iff_eq, ByteArray.mk.injEq]
private theorem slice_beq (a b : ByteSlice) :
    (a == b) = true ↔ a.toByteArray = b.toByteArray := array_beq _ _
theorem shared_iff (v : View) (bs : ByteArray) :
    sharedStartupTable v bs = true ↔ ∃ origins, startupTableOrigins v bs = some origins ∧
      v.pht.len ≠ 0 ∧ v.pht.pos+v.pht.len ≤ bs.size ∧
      ∀ pos ∈ origins, pos+v.pht.len ≤ bs.size ∧
      (bs.toByteSlice pos (pos+v.pht.len)).toByteArray =
        (bs.toByteSlice v.pht.pos (v.pht.pos+v.pht.len)).toByteArray := by
  cases h : startupTableOrigins v bs <;> simp [sharedStartupTable,h,slice_beq,Span.within,and_assoc]
private theorem mapM_length (f : α → Except String β) {xs : List α} {ys : List β}
    (h : xs.mapM f = .ok ys) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil => change (Except.ok [] : Except String (List β)) = Except.ok ys at h; cases h; rfl
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    cases hx : f x with
    | error msg => simp [hx, bind, Except.bind] at h
    | ok a =>
      cases ht : xs.mapM f with
      | error msg => simp [hx,ht, bind, Except.bind] at h
      | ok tail =>
        have hlen := ih ht
        simp [hx,ht,bind,Except.bind,pure,Except.pure] at h
        subst ys; simp [hlen]
theorem pht_origins_count {p : Span} {l : List LoadPages} {xs : List (Option Nat)} {ys : List Nat}
    (h : phtOrigins p l xs = .ok ys) : ys.length = xs.length := mapM_length _ h
private theorem fromOption {x : Except ε α} {y : α} (h : x.toOption = some y) : x = .ok y := by
  cases x with
  | error e => contradiction
  | ok a => cases h; rfl

theorem startup_origins_three {v : View} {b : ByteArray} {ys : List Nat}
    (h : startupTableOrigins v b = some ys) : ys.length = 3 := by
  unfold startupTableOrigins at h
  obtain ⟨base, _, hp⟩ := Option.bind_eq_some_iff.mp h
  exact pht_origins_count (fromOption hp)
end Patchelf.Elf.ClassView
#print axioms Patchelf.Elf.ClassView.shared_iff

#print axioms Patchelf.Elf.ClassView.startup_origins_three
