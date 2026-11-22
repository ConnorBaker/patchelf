import Patchelf.Elf.StoredNeeded
namespace VersionSupport
def allFacts {P : α → Prop} (get : (x : α) → Except String (PLift (P x)))
    (xs : List α) : Except String (PLift (∀ x ∈ xs, P x)) :=
  let rec go (rest : List α) (finish : (∀ x ∈ rest, P x) → ∀ x ∈ xs, P x) :
      Except String (PLift (∀ x ∈ xs, P x)) :=
    match rest with
    | [] => .ok ⟨finish (by simp)⟩
    | x::tail => do
      let ⟨head⟩ ← get x
      go tail (fun kept => finish (by simpa only [List.forall_mem_cons] using And.intro head kept))
  go xs id


end VersionSupport
