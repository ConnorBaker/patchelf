import OSMeaning
open Patchelf.Elf Patchelf.Elf.ClassView Encoder
namespace FixedOrigin.OS

local instance : LawfulBEq ByteArray := byteArrayLawfulBEq

private theorem list_eq (xs ys : List (Nat × ByteSlice))
    (h : xs.map (fun (tag,s) => (tag,s.toByteArray)) = ys.map (fun (tag,s) => (tag,s.toByteArray))) :
    (xs == ys) = true := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.map_cons,List.cons.injEq,Prod.mk.injEq] at h
      rw [List.cons_beq_cons,ih ys h.2]
      change ((x.1 == y.1 && x.2.toByteArray == y.2.toByteArray) && true) = true
      simp [h.1.1,h.1.2]

theorem published (old : (osPathPayloads src).map values = .ok x)
    (new : (osPathPayloads out).map values = .ok x) :
    ∃ a b, osPathPayloads src = .ok a ∧ osPathPayloads out = .ok b ∧ (a == b) = true := by
  cases h : osPathPayloads src <;> simp [h,Except.map] at old
  cases g : osPathPayloads out <;> simp [g,Except.map] at new
  rename_i a b
  refine ⟨a,b,rfl,rfl,?_⟩
  rw [← Array.beq_toList]
  apply list_eq
  simpa only [values,Array.toList_map] using congrArg Array.toList (old.trans new.symm)

theorem congruent (ps : List Segment) (a : Values)
    (eq : ∀ p ∈ ps, included p = true → p.file.within size = true →
      f p.file.pos (p.file.pos+p.file.len) = g p.file.pos (p.file.pos+p.file.len)) :
    collect size f ps a = collect size g ps a := by
  induction ps generalizing a with
  | nil => rfl
  | cons p ps ih =>
    by_cases live : included p = true <;> by_cases fit : p.file.within size = true
    all_goals simp [collect,List.forIn_cons,live,fit,bind,Except.bind,pure,Except.pure] at ⊢
    all_goals first | exact ih _ (fun k hk => eq k (by simp [hk])) | skip
    rw [eq p (by simp) live fit]
    exact ih _ (fun k hk => eq k (by simp [hk]))

end FixedOrigin.OS
