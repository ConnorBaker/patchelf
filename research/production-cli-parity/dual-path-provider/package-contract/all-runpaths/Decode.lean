import Election
import Patchelf.Elf.ClassView
namespace PackageRpath
open Patchelf.Elf ClassView

private theorem filterMapM_natural (xs : List α) (f : α → Except String (Option β))
    (g : γ → Except String (Option δ)) (put : α → γ) (convert : β → δ)
    (step : ∀ x, g (put x) = Option.map convert <$> f x) :
    (xs.map put).filterMapM g = List.map convert <$> xs.filterMapM f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,List.filterMapM_cons,List.filterMapM_cons,step]
    cases h : f x with
    | error _ => rfl
    | ok val =>
      cases h' : xs.filterMapM f <;> cases val <;>
        simp [ih,h',Functor.map,Except.map,Bind.bind,Except.bind,Pure.pure,Except.pure]

/-- Retagging commutes with the actual four-tag decoder, including lookup failures. -/
theorem tag_refs (pool : ByteArray) (rows : Array (Nat × Nat)) :
    refStrings pool (rows.map promote) = Array.map promote <$> refStrings pool rows := by
  let read := fun r : Nat × Nat => if stringRefTag r.1 then some <$> readRef pool r else pure none
  have step (r : Nat × Nat) : read (promote r) = Option.map promote <$> read r := by
    obtain ⟨k,i⟩ := r
    by_cases path : k=29
    · subst k
      cases h : (StringTable.mk pool).lookup i <;>
        simp [read,promote,stringRefTag,readRef,h,Functor.map,Except.map,Pure.pure,Except.pure]
    · cases h : (StringTable.mk pool).lookup i <;> cases h' : stringRefTag k <;>
        simp [read,promote,path,h',readRef,h,Functor.map,Except.map,Pure.pure,Except.pure]
  rcases rows with ⟨xs⟩
  simp only [refStrings,readRefs,List.map_toArray,List.filterMapM_toArray]
  change List.toArray <$> (xs.map promote).filterMapM read =
    Array.map promote <$> (List.toArray <$> xs.filterMapM read)
  rw [filterMapM_natural xs read read _ _ step]
  simp [Functor.map_map]

end PackageRpath
