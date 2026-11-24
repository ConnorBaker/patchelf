import Editor.SearchPath
open Editor.SearchPath
namespace NixFixup
abbrev Probe := ByteArray × Bool
inductive Opened (src : ByteArray) : List Probe → Void IO.RealWorld → Void IO.RealWorld → Prop
  | nil : Opened src [] w w
  | cons : provider src p none w = .ok b mid → Opened src ps mid next → Opened src ((p,b)::ps) w next
end NixFixup
namespace Recorded
export NixFixup (Opened)
abbrev Log := List NixFixup.Probe
abbrev M := StateM Log

def ask (eligible : ByteArray → Bool) (p : ByteArray) : M Bool := fun pre =>
  (eligible p, (p,eligible p) :: pre)

private def R (src : ByteArray) (x : M α) (y : IO α) (v : Id α) := ∀ pre, ∃ ps,
  x pre = (v, ps.reverse ++ pre) ∧ ∀ w next rest, Opened src (ps ++ rest) w next →
    ∃ mid, y w = .ok v mid ∧ Opened src rest mid next

private theorem ret (v : α) : R src (pure v) (pure v) (pure v) := fun _ =>
  ⟨[], by simp; rfl, fun w _ _ h => ⟨w,rfl,h⟩⟩

private theorem seq (h : R src x y v) (f : ∀ a, R src (g a) (k a) (j a)) :
    R src (x >>= g) (y >>= k) (v >>= j) := by
  intro pre
  obtain ⟨xs,hx,ex⟩ := h pre
  obtain ⟨ys,hy,ey⟩ := f v (xs.reverse ++ pre)
  refine ⟨xs ++ ys, ?_, fun w next rest obs => ?_⟩
  · change g (x pre).1 (x pre).2 = (j v, (xs ++ ys).reverse ++ pre)
    simpa [hx,List.append_assoc] using hy
  · obtain ⟨mid,h1,h2⟩ := ex w next (ys ++ rest) (by simpa using obs)
    obtain ⟨last,h3,h4⟩ := ey mid next rest h2
    exact ⟨last,by change (EST.bind y k) w = .ok (j v) last; simpa [EST.bind,h1] using h3,h4⟩

private theorem get (eligible : ByteArray → Bool) (p : ByteArray) :
    R src (ask eligible p) (provider src p none) (eligible p) := by
  intro pre
  exact ⟨[(p,eligible p)], rfl, fun _ _ _ h => by cases h with | cons read tail => exact ⟨_,read,tail⟩⟩

private theorem filt {f : α → M Bool} {g : α → IO Bool} {j : α → Id Bool} (h : ∀ a, R src (f a) (g a) (j a)) (xs : List α) :
    R src (xs.filterM f) (xs.filterM g) (xs.filterM j) := by
  have aux (acc : List α) : R src (List.filterAuxM f xs acc) (List.filterAuxM g xs acc) (List.filterAuxM j xs acc) := by
    induction xs generalizing acc with
    | nil => exact ret _
    | cons a xs ih => exact seq (h a) fun b => ih _
  exact seq (aux []) fun _ => ret _

private theorem loop {f : α → β → M (ForInStep β)} {g : α → β → IO (ForInStep β)} {j : α → β → Id (ForInStep β)} (h : ∀ a s, R src (f a s) (g a s) (j a s)) (xs : List α) (s : β) :
    R src (forIn xs s f) (forIn xs s g) (forIn xs s j) := by
  induction xs generalizing s with
  | nil => exact ret _
  | cons a xs ih =>
    simp only [List.forIn_cons]
    exact seq (h a s) fun | .done _ => ret _ | .yield _ => ih _

private theorem shrinkR (src : ByteArray) (dirs : List ByteArray) (eligible : ByteArray → Bool) (ns prefixes : List ByteArray) :
    R src (shrinkDirs (ask eligible) dirs ns prefixes) (shrinkDirs (fun p => provider src p none) dirs ns prefixes)
      (shrinkDirs (m := Id) eligible dirs ns prefixes) := by
  unfold shrinkDirs
  refine seq (loop ?_ _ _) ?_
  · intro d s
    dsimp only
    repeat' first | split | apply ret | apply seq (filt ?_ _) | apply seq (get _ _) | intro
  · intro a; dsimp only; repeat' first | split | apply ret

def answerDirs (eligible : ByteArray → Bool) (dirs : List ByteArray) (ns prefixes : List ByteArray) : ByteArray × Log :=
  let (target, rev) := (shrinkDirs (ask eligible) dirs ns prefixes).run []
  (target, rev.reverse)

def answer (eligible : ByteArray → Bool) (path : ByteArray) (ns prefixes : List ByteArray) :=
  answerDirs eligible (components path prefixes.isEmpty) ns prefixes

theorem selected (src path : ByteArray) (eligible : ByteArray → Bool) (ns prefixes : List ByteArray)
    (h : Opened src (answer eligible path ns prefixes).2 w next) :
    shrink (fun p => provider src p none) path ns prefixes none w = .ok (shrink (m := Id) eligible path ns prefixes) next := by
  obtain ⟨ps, eq, run⟩ := shrinkR src (components path prefixes.isEmpty) eligible ns prefixes []
  simp [answer,answerDirs,StateT.run,eq] at h
  obtain ⟨_,head,tail⟩ := run w next [] (by simpa using h)
  cases tail; exact head

theorem target (path : ByteArray) (eligible : ByteArray → Bool) (ns prefixes : List ByteArray) :
    (answer eligible path ns prefixes).1 = shrink (m := Id) eligible path ns prefixes := by
  obtain ⟨_,eq,_⟩ := shrinkR path (components path prefixes.isEmpty) eligible ns prefixes []
  simp [answer,answerDirs,StateT.run,eq,shrink]

end Recorded
