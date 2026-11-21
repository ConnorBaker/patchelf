import Patchelf.Elf.ClassPathSlot
namespace Patchelf.Elf.ClassView.ModeSource

def tagOnly (tag : Nat) (r : Nat × α) : Nat × α := if pathTag r.1 then (tag,r.2) else r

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
  simp only [refStrings,List.map_toArray,List.filterMapM_toArray]
  change List.toArray <$> (xs.map (tagOnly tag)).filterMapM read =
    Array.map (tagOnly tag) <$> (List.toArray <$> xs.filterMapM read)
  rw [filterMapM_natural xs read read _ _ step]
  simp [Functor.map_map]

end Patchelf.Elf.ClassView.ModeSource
