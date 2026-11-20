import ClassScalarRead
open Patchelf.Elf Patchelf.Elf.ClassView
namespace Patchelf.Elf.AllocationGeometry
 theorem read_congr (f : Format) (a b : ByteArray) (oa ob n : Nat)
    (same : ∀ i < n, a[oa+i]? = b[ob+i]?) : f.read a oa n = f.read b ob n := by
  let step := fun (bs : ByteArray) off (v i : Nat) =>
    v*256+(bs[off+f.digit n (n-1-i)]?.getD 0).toNat
  have folds : ∀ xs : List Nat, (∀ i ∈ xs, i < n) → ∀ v,
      xs.foldl (step a oa) v = xs.foldl (step b ob) v := by
    intro xs; induction xs with
    | nil => intro _ _; rfl
    | cons i xs ih =>
      intro bound v
      have digit : f.digit n (n-1-i) < n := by
        have hi := bound i (by simp)
        unfold Format.digit; split <;> omega
      simp only [List.foldl_cons,step,same _ digit]
      exact ih (fun j hj => bound j (by simp [hj])) _
  simpa [Format.read,step] using folds (List.range' 0 n) (by
    intro i hi; obtain ⟨j,hj,eq⟩ := List.mem_range'.mp hi; omega) 0
end Patchelf.Elf.AllocationGeometry
