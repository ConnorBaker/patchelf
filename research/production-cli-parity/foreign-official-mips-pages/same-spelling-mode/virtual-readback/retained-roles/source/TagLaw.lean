import Patchelf.Elf.ClassPathSlot
namespace Patchelf.Elf.ClassView.ModeSource

def tagOnly (tag : Nat) (r : Nat × α) : Nat × α := if pathTag r.1 then (tag,r.2) else r

private theorem filterMapM_natural [Monad m] [LawfulMonad m] (xs : List α) (f : α → m (Option β))
    (g : γ → m (Option δ)) (put : α → γ) (convert : β → δ)
    (step : ∀ x, g (put x) = Option.map convert <$> f x) :
    (xs.map put).filterMapM g = List.map convert <$> xs.filterMapM f := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.filterMapM_cons,step,bind_map_left,map_bind]
    congr 1
    funext val
    cases val <;> simp [ih,Functor.map_map]

/-- All outcomes of the actual four-tag decoder, with either byte order and
    any active row count. No source spelling or validity precondition. -/
theorem tag_refs (pool : ByteArray) (rows : Array (Nat × Nat)) (mode : tag = 15 ∨ tag = 29) :
    refStrings pool (rows.map (tagOnly tag)) = Array.map (tagOnly tag) <$> refStrings pool rows := by
  let read := fun r : Nat × Nat => if stringRefTag r.1 then some <$> readRef pool r else pure none
  have step (r : Nat × Nat) :
      read (tagOnly tag r) = Option.map (tagOnly tag) <$> read r := by
    obtain ⟨k,i⟩ := r
    by_cases path : pathTag k = true
    · have known : stringRefTag k = true := by
        simp only [pathTag,Bool.or_eq_true,beq_iff_eq] at path
        rcases path with rfl | rfl <;> rfl
      have target : stringRefTag tag = true := by rcases mode with rfl | rfl <;> rfl
      cases h : (StringTable.mk pool).lookup i <;>
        simp [read,tagOnly,path,known,target,readRef,h,Functor.map,Except.map,Pure.pure,Except.pure]
    · cases h : (StringTable.mk pool).lookup i <;> cases h' : stringRefTag k <;>
        simp [read,tagOnly,path,h',readRef,h,Functor.map,Except.map,Pure.pure,Except.pure]
  rcases rows with ⟨xs⟩
  simpa [refStrings,read,List.map_toArray,List.filterMapM_toArray,Functor.map_map] using
    congrArg (List.toArray <$> ·) (filterMapM_natural xs read read _ _ step)

end Patchelf.Elf.ClassView.ModeSource
