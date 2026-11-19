import GapProgramAction
namespace ElfDenotation.GapProgramAction
open Growth Growth.FormatSpec ScalarDescriptionProbe NameOnly.RuntimeCore SharedDocument

private theorem row_election (h : row rx rw relro ri wi li di poolSize dynSize backing i p = .ok t) :
    t.kind = p.kind ∧ (i = di → t.address.val = rw.address.val-backing) := by
  unfold row at h
  by_cases idx : i = di
  · subst i
    have fit (w : Word .elf64) : w.val-backing < 256^8 := lt_of_le_of_lt (Nat.sub_le ..) w.isLt
    by_cases size : dynSize < 256^8 <;>
      simp [word,boundedWord,fit,size,Bind.bind,Except.bind,Pure.pure,Except.pure] at h
    subst t
    exact ⟨rfl,fun _ => rfl⟩
  · simp only [beq_iff_eq,idx,↓reduceIte,Bind.bind,Except.bind,Pure.pure,Except.pure] at h
    repeat' first | split at h | cases h
    all_goals exact ⟨rfl,fun e => (idx e).elim⟩

theorem dynamic_election {ps result : List Program}
    (selected : ps.zipIdx.filter (fun x => x.1.kind.val == 2) = [(dyn,di)])
    (action : rows rx rw relro ri wi li di poolSize dynSize backing ps = .ok result) :
    (result.filter (fun p => p.kind.val == 2)).map (fun p => p.address.val) =
      [rw.address.val-backing] := by
  have rel := List.mapM_eq_ok_iff_forall₂.mp action
  have tracked := rel.imp (S := fun (x : Program × Nat) (t : Program) =>
      t.kind = x.1.kind ∧ (x.2 = di → t.address.val = rw.address.val-backing))
      (fun _ _ h => row_election h)
  have chosen := List.rel_filter (p := fun (x : Program × Nat) => x.1.kind.val == 2)
    (q := fun (t : Program) => t.kind.val == 2) (fun _ _ h => by simp only [h.1]) tracked
  rw [selected] at chosen
  obtain ⟨t,only⟩ := List.length_eq_one_iff.mp (by simpa using chosen.length_eq.symm)
  rw [only] at chosen ⊢
  simp only [List.map_cons,List.map_nil,(List.forall₂_cons.mp chosen).1.2 rfl]

end ElfDenotation.GapProgramAction
