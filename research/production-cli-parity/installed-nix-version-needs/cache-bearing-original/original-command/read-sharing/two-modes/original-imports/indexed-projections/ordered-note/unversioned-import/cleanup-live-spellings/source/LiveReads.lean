import CleanupPlanned
open Patchelf.Elf ClassView StoredNeeded MappedPathSet
namespace CleanupProof.Live

def enroll (target : PathNameSource) (ps : List (PathNameRole × Span)) (init : List Span) :
    Except String (List Span) := do
  let mut reads := init
  for (role,area) in ps do
    for s in spellingReads role.pool (roleNames target role true) do
      reads := ⟨area.pos+s.pos,s.len⟩::reads
  return reads

theorem enroll_append (target : PathNameSource) (ps) (initial) :
    enroll target ps initial = (· ++ initial) <$> enroll target ps [] := by
  simp only [enroll,pure_bind,bind_pure,List.forIn_pure_yield_eq_foldl]
  change Except.ok _ = Except.ok _
  congr 1
  apply List.foldl_hom (· ++ initial) (init := [])
  rintro xs ⟨role,area⟩
  apply List.foldl_hom (· ++ initial) (fun _ _ => rfl)

theorem loop_keeps (xs : List α) (f : α → List Span → Except String (ForInStep (List Span)))
    (keep : ∀ x init z, f x init = .ok z → ∀ s ∈ init,
      s ∈ (match z with | .yield out | .done out => out)) (init out) (run : forIn xs init f = .ok out) :
    ∀ s ∈ init, s ∈ out := by
  induction xs generalizing init with
  | nil => cases run; exact fun _ h => h
  | cons x xs ih =>
    rw [List.forIn_cons] at run
    cases h : f x init with
    | error e => simp [h,bind,Except.bind] at run
    | ok z =>
      cases z with
      | done ys => cases (show Except.ok ys = Except.ok (ε:=String) out by simpa [h,bind,Except.bind,pure,Except.pure] using run); exact keep x _ _ h
      | yield ys => exact fun s hs => ih ys (by simpa [h,bind,Except.bind] using run) s (keep x _ _ h s hs)
end CleanupProof.Live
