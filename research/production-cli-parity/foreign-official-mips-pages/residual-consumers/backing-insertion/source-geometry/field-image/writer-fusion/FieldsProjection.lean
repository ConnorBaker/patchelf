import Projection
open Patchelf Elf ClassView
namespace Patchelf.Research.FieldFusion

theorem project_owners (v : View) (source : ByteArray) (moves : Array Move)
    (put : PutField α) (put' : PutField β) (π : α → β)
    (word : ∀ a s b k n, Projects (put a s b k n) (put' (π a) s b k n) π)
    (a : α) : Projects (foldOwners v source a moves put)
      (foldOwners v source (π a) moves put') π := by
  unfold foldOwners
  apply project_bind _ _ π _ _ π
  · rw [←Array.forIn_toList,←Array.forIn_toList]
    apply project_list
    intro s _ a
    dsimp only
    split
    · apply project_same_bind
      intro _
      apply project_bind _ _ π _ _ (projectStep π)
      · apply project_range
        intro i a
        dsimp only
        split
        · apply project_same_bind
          intro _
          apply project_bind _ _ π _ _ (projectStep π) (word a _ _ _ _)
          intro a z hz; cases hz; rfl
        · intro z hz; cases hz; rfl
      intro a z hz; cases hz; rfl
    · intro z hz; cases hz; rfl
  intro a z hz; cases hz; rfl

theorem project_dynamic (v : View) (source : ByteArray) (moves : Array Move)
    (tab sz path addr size tag index : Nat)
    (put : PutField α) (put' : PutField β) (π : α → β)
    (word : ∀ a s b k n, Projects (put a s b k n) (put' (π a) s b k n) π)
    (a : α) : Projects (dynamicFields v source a moves tab sz path addr size tag index put)
      (dynamicFields v source (π a) moves tab sz path addr size tag index put') π := by
  unfold dynamicFields
  apply project_bind _ _ π _ _ π (word a _ _ _ _)
  intro a
  apply project_bind _ _ π _ _ π (word a _ _ _ _)
  intro a
  apply project_bind _ _ π _ _ π (word a _ _ _ _)
  intro a
  apply project_bind _ _ π _ _ π (word a _ _ _ _)
  intro a
  simpa only [bind_pure] using project_owners v source moves put put' π word a

theorem project_moved (v : View) (source : ByteArray) (moves : Array Move)
    (ds : Nat) (interp : Option Nat) (load size : Nat)
    (put : PutField α) (put' : PutField β) (π : α → β)
    (word : ∀ a s b k n, Projects (put a s b k n) (put' (π a) s b k n) π)
    (a : α) : Projects (movedFields v source a moves ds interp load size put)
      (movedFields v source (π a) moves ds interp load size put') π := by
  unfold movedFields
  apply project_bind _ _ π _ _ π
  · rw [←Array.forIn_toList,←Array.forIn_toList]
    apply project_list
    intro m _ a
    apply project_bind _ _ π _ _ (projectStep π)
    · apply project_list
      rintro ⟨k,n⟩ _ a
      apply project_bind _ _ π _ _ (projectStep π) (word a _ _ _ _)
      intro a z hz; cases hz; rfl
    intro a
    dsimp only
    split
    · split
      · apply project_bind _ _ π _ _ (projectStep π)
        · apply project_list
          rintro ⟨k,n⟩ _ a
          apply project_bind _ _ π _ _ (projectStep π) (word a _ _ _ _)
          intro a z hz; cases hz; rfl
        intro a z hz; cases hz; rfl
      · intro z hz; contradiction
    · intro z hz; cases hz; rfl
  intro a
  apply project_bind _ _ π _ _ π
  · apply project_list
    intro k _ a
    apply project_bind _ _ π _ _ (projectStep π) (word a _ _ _ _)
    intro a z hz; cases hz; rfl
  intro a z hz; cases hz; rfl

#print axioms project_moved
end Patchelf.Research.FieldFusion
