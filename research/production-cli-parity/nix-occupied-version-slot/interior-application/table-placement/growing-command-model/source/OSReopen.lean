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

private theorem congruent (ps : List Segment) (a : Values)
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

def Clear (t : View) (p n : Nat) : Prop :=
  ∀ q ∈ t.segments.toList, included q = true → Separate p n q.file.pos q.file.len
instance : Decidable (Clear t p n) := by unfold Clear; infer_instance

theorem filled {src : ByteArray} (h : view out = .ok v) (shape : out = encodeBody t ∨
    out = src.copySlice p (encodeBody t) p n)
    (sourceFit : p+n ≤ src.size) (room : p+n ≤ encodedFileSize t) (free : Clear v p n) :
    (osPathPayloads out).map values = collect (encodedFileSize t) (Payload.plannedWindow t) v.segments.toList #[] := by
  rw [read h]
  have dest : p+n ≤ (encodeBody t).size := by simpa [encodeBody_size_eq] using room
  rcases shape with rfl | rfl
  · rw [encodeBody_size_eq]
    exact congruent _ _ (fun q _ _ _ => Payload.plannedWindow_eq ..)
  · rw [fill_size sourceFit dest,encodeBody_size_eq]
    apply congruent
    intro q mem live fit
    have limit : q.file.pos+q.file.len ≤ (encodeBody t).size := by
      simpa only [encodeBody_size_eq,Span.within,decide_eq_true_eq] using fit
    exact (fill_window sourceFit dest limit (free q mem live)).trans (Payload.plannedWindow_eq ..)
end FixedOrigin.OS
#print axioms FixedOrigin.OS.filled
#print axioms FixedOrigin.OS.published
