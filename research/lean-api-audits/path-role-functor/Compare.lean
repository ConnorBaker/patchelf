import Patchelf.Elf.PathRoleRequest
import Patchelf.Elf.MixedPathSpelling
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.NeededReplacement
namespace Compare
def renameRefs {F : Type → Type} [Functor F] (names : List StoredNeeded.Names) (rows : Array (Nat × F ByteArray)) :=
  rows.map fun (k,n) => (k, if k == 1 then StoredNeeded.rename names <$> n else n)

def request {F : Type → Type} [Applicative F] (req : Option (Nat × ByteArray)) (names : List StoredNeeded.Names)
    (old : PathRoleValue (F ByteArray)) : PathRoleValue (F ByteArray) :=
  let role := if names.isEmpty then old else {old with retained := renameRefs names old.retained}
  match req with
  | none => {role with paths := #[]}
  | some (tag,text) => role.setPath tag (pure ((StringTable.findNullFrom text 0 0).getD text)) text.isEmpty

theorem strict (r : PathRoleValue ByteArray) (req names) :
    (request (F:=Id) req names r) = r.request req names := by
  cases names <;> rfl
theorem bare (xs : Array (Nat × Option ByteArray)) (ns) :
    (renameRefs (F:=Option) ns xs) = renameProviderRefs ns xs := rfl
private theorem noRename (xs : Array (Nat × Option ByteArray)) : renameRefs [] xs = xs := by
  refine Array.ext (by simp [renameRefs]) ?_
  intro i hi hj
  rw [show (renameRefs [] xs)[i] = (xs[i].1, if xs[i].1 == 1 then StoredNeeded.rename [] <$> xs[i].2 else xs[i].2) by simp [renameRefs]]
  rcases xs[i] with ⟨k,n⟩
  cases n <;> simp [StoredNeeded.rename]

theorem partialSet (xs : Array (Nat × Option ByteArray)) (pairs tag text) :
    request (F:=Option) (some (tag,text)) pairs (observePathRole xs) =
    (observePathRole (renameProviderRefs pairs xs)).setPath tag (some ((StringTable.findNullFrom text 0 0).getD text)) text.isEmpty := by
  rw [←bare]
  cases pairs with
  | nil => rw [noRename]; rfl
  | cons a rest =>
    simp only [request,List.isEmpty_cons,Bool.false_eq_true,↓reduceIte,observe_eq,PathRoleValue.setPath,renameRefs,Array.filter_map]
    simp only [Function.comp_def, Array.isEmpty, Array.size_map]
    rfl
end Compare
