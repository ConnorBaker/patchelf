import Patchelf.Elf.InitialLoadTail
open Patchelf.Elf Patchelf.Elf.ClassView
namespace Patchelf.Elf.ClassView.InitialLoadTail
private theorem pass {x : Except String α} {f : α → Except String β}
    (h : x >>= f = .ok y) : ∃ z, x = .ok z ∧ f z = .ok y := by
  cases x <;> simp_all [bind, Except.bind]

theorem post {d : Demand} (nonempty : d.isEmpty = false) (h : place d raw = .ok out) :
    ∃ v, view out = .ok v ∧ retain d v out = .ok () := by
  unfold place at h
  simp only [nonempty, Bool.false_eq_true, ↓reduceIte, pure_bind] at h
  obtain ⟨v,hv,h⟩ := pass h
  split at h
  · rename_i good
    cases h
    refine ⟨v,hv,?_⟩
    cases hr : retain d v raw with
    | error _ => rw [hr] at good; contradiction
    | ok u => cases u; rfl
  · obtain ⟨_,_,h⟩ := pass h
    obtain ⟨_,_,h⟩ := pass h
    obtain ⟨v',fresh,h⟩ := pass h
    obtain ⟨⟨⟩,final,h⟩ := pass h
    cases h
    exact ⟨v',fresh,final⟩
end Patchelf.Elf.ClassView.InitialLoadTail
#print axioms Patchelf.Elf.ClassView.InitialLoadTail.post
