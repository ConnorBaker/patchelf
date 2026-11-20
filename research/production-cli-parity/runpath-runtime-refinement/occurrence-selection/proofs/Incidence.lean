import Patchelf.Elf.ClassPlacement
open Patchelf.Elf.ClassView

namespace Incidence
def one (xs : Array α) (pred : α → Bool) (role : String) : Except String (α × Nat) := do
  let #[occ] := xs.zipIdx.filter (fun occ => pred occ.1) | throw s!"expected one {role}"
  return occ

theorem elected {xs : Array α} {p : α → Bool} {role : String} {occ : α × Nat}
    (h : one xs p role = .ok occ) :
    xs[occ.2]? = some occ.1 ∧ p occ.1 ∧
    ∀ x i, xs[i]? = some x → p x → (x,i) = occ := by
  unfold one at h
  generalize eq : xs.zipIdx.filter (fun t => p t.1) = kept at h
  obtain ⟨l⟩ := kept
  rcases l with _ | ⟨pair, _ | ⟨b,bs⟩⟩
  · contradiction
  ·
    have same : pair = occ := Except.ok.inj h
    subst occ
    have mm : pair ∈ xs.zipIdx.filter (fun t => p t.1) := by rw [eq]; simp
    obtain ⟨mem,yes⟩ := Array.mem_filter.mp mm
    refine ⟨Array.mem_zipIdx_iff_getElem?.mp mem,yes,?_⟩
    intro x i read keep
    have other : (x,i) ∈ xs.zipIdx.filter (fun t => p t.1) :=
      Array.mem_filter.mpr ⟨Array.mem_zipIdx_iff_getElem?.mpr read,keep⟩
    rw [eq] at other
    simpa using other
  · contradiction

theorem original (xs : Array α) (p : α → Bool) (role : String) :
    (one xs p role).map Prod.snd = uniqueIndex xs p role := by
  let kept := xs.zipIdx.filter (fun t => p t.1)
  have indices : kept.map Prod.snd = xs.zipIdx.filterMap (fun (x,i) => if p x then some i else none) := by
    rw [← Array.filterMap_eq_map (f := Prod.snd) rfl]
    exact Array.filterMap_filter
  unfold uniqueIndex one
  rw [← indices]
  rw [show xs.zipIdx.filter (fun t => p t.1) = kept from rfl]
  generalize kept = hits
  obtain ⟨l⟩ := hits
  have unmap : (Array.mk l).map Prod.snd = ⟨l.map Prod.snd⟩ := by simp
  rw [unmap]
  rcases l with _ | ⟨x,_ | ⟨y,ys⟩⟩ <;> rfl

end Incidence
