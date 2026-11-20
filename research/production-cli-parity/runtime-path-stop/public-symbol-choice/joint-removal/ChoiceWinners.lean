import ObserveLaw
open Patchelf.CLI Patchelf.Elf.ClassView

private theorem accept_iff (candidate : Except String ByteArray)
    (check : ByteArray → Except String Unit) (out : ByteArray)
    (h : (do let b ← candidate; check b; pure b) = .ok out) : check out = .ok () := by
  cases candidate with
  | error e => contradiction
  | ok b =>
    change (do check b; pure b) = .ok out at h
    cases eq : check b with
    | error e => simp [eq, Bind.bind, Except.bind] at h
    | ok _ =>
      have same : b = out := by simpa [eq, Bind.bind, Except.bind, pure, Except.pure] using h
      simpa [← same] using eq

theorem all_removal_choices {src out : ByteArray} {r : PathNameSource}
    (acquired : pathNameSource src = .ok (some r)) (preferred : Except String ByteArray)
    (result : chooseRemoval src (some r) preferred = .ok out) :
    pathNameRoles out = .ok (some r.meaning.withoutPaths) := by
  apply checked_removal acquired
  unfold chooseRemoval at result
  simp only at result
  split at result
  · rename_i b h
    cases result
    exact accept_iff _ _ _ h
  · split at result
    · rename_i b h
      cases result
      exact accept_iff _ _ _ h
    · split at result
      · rename_i b h
        cases result
        exact accept_iff _ _ _ h
      · cases result
