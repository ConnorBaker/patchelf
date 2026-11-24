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
abbrev M (σ : Type) := StateM (σ × Log)

variable {m : Type → Type} {σ : Type} [Monad m] [MonadLiftT m (StateM σ)] [LawfulMonadLiftT m (StateM σ)]

private abbrev run (x : m α) (s : σ) := (monadLift x : StateM σ α) s
private theorem runPure (a : α) (s : σ) : run (pure a : m α) s = (a,s) := by
  unfold run; rw [monadLift_pure]; rfl
private theorem runSeq (x : m α) (f : α → m β) (s : σ) :
    run (x >>= f) s = run (f (run x s).1) (run x s).2 := by
  unfold run; rw [monadLift_bind]; rfl

def askM (eligible : ByteArray → m Bool) (p : ByteArray) : M σ Bool := fun (s,pre) =>
  let (b,t) := run (eligible p) s
  (b, t, (p,b)::pre)

private def R (src : ByteArray) (x : M σ α) (y : IO α) (v : m α) := ∀ s pre, ∃ ps,
  x (s,pre) = ((run v s).1, (run v s).2, ps.reverse ++ pre) ∧ ∀ w next rest, Opened src (ps ++ rest) w next →
    ∃ mid, y w = .ok (run v s).1 mid ∧ Opened src rest mid next

private theorem ret (v : α) : R src (pure v : M σ _) (pure v) (pure v : m _) := by
  intro s pre; refine ⟨[],?_,fun w _ _ h => ⟨w,?_,h⟩⟩ <;> rw [runPure] <;> rfl

private theorem seq {x : M σ α} {v : m α} (h : R src x y v) (f : ∀ a, R src (g a) (k a) (j a)) :
    R src (x >>= g) (y >>= k) (v >>= j) := by
  intro s pre
  obtain ⟨xs,hx,ex⟩ := h s pre
  obtain ⟨ys,hy,ey⟩ := f (run v s).1 (run v s).2 (xs.reverse ++ pre)
  refine ⟨xs ++ ys, ?_, fun w next rest obs => ?_⟩
  · rw [runSeq]; change g (x (s,pre)).1 (x (s,pre)).2 = _
    simpa [hx,List.append_assoc] using hy
  · obtain ⟨mid,h1,h2⟩ := ex w next (ys ++ rest) (by simpa using obs)
    obtain ⟨last,h3,h4⟩ := ey mid next rest h2
    exact ⟨last,by rw [runSeq]; change (EST.bind y k) w = _; simpa [EST.bind,h1] using h3,h4⟩

omit [Monad m] [LawfulMonadLiftT m (StateM σ)] in
private theorem get (eligible : ByteArray → m Bool) (p : ByteArray) :
    R src (askM eligible p : M σ _) (provider src p none) (eligible p) := by
  intro s pre; exact ⟨[(p,(run (eligible p) s).1)],rfl,fun _ _ _ h => by cases h with | cons h t => exact ⟨_,h,t⟩⟩

private theorem filt {f : α → M σ Bool} {g : α → IO Bool} {j : α → m Bool} (h : ∀ a, R src (f a) (g a) (j a)) (xs : List α) :
    R src (xs.filterM f) (xs.filterM g) (xs.filterM j) := by
  have aux (acc : List α) : R src (List.filterAuxM f xs acc) (List.filterAuxM g xs acc) (List.filterAuxM j xs acc) := by
    induction xs generalizing acc with
    | nil => exact ret _
    | cons a xs ih => exact seq (h a) fun b => ih _
  exact seq (aux []) fun _ => ret _

private theorem loop {f : α → β → M σ (ForInStep β)} {g : α → β → IO (ForInStep β)} {j : α → β → m (ForInStep β)} (h : ∀ a s, R src (f a s) (g a s) (j a s)) (xs : List α) (s : β) :
    R src (forIn xs s f) (forIn xs s g) (forIn xs s j) := by
  induction xs generalizing s with
  | nil => exact ret _
  | cons a xs ih =>
    simp only [List.forIn_cons]
    exact seq (h a s) fun | .done _ => ret _ | .yield _ => ih _

private theorem shrinkR (src : ByteArray) (dirs : List ByteArray) (eligible : ByteArray → m Bool) (ns prefixes : List ByteArray) :
    R src (shrinkDirs (askM eligible : _ → M σ Bool) dirs ns prefixes) (shrinkDirs (fun p => provider src p none) dirs ns prefixes)
      (shrinkDirs eligible dirs ns prefixes) := by
  unfold shrinkDirs
  refine seq (loop ?_ _ _) ?_
  · intro d s
    dsimp only
    repeat' first | split | apply ret | apply seq (filt ?_ _) | apply seq (get _ _) | intro
  · intro a; dsimp only; repeat' first | split | apply ret


def answerMDirs (eligible : ByteArray → m Bool) (s : σ) (dirs : List ByteArray) (ns prefixes : List ByteArray) :=
  let (target, t, rev) := (shrinkDirs (askM eligible : _ → M σ Bool) dirs ns prefixes).run (s,[])
  (target, t, rev.reverse)

abbrev answerM (eligible : ByteArray → m Bool) (s : σ) (path : ByteArray) (ns prefixes : List ByteArray) :=
  answerMDirs eligible s (components path prefixes.isEmpty) ns prefixes

theorem selectedM (src path : ByteArray) (eligible : ByteArray → m Bool) (s : σ) (ns prefixes : List ByteArray)
    (h : Opened src (answerM eligible s path ns prefixes).2.2 w next) :
    shrink (fun p => provider src p none) path ns prefixes none w = .ok (run (shrink eligible path ns prefixes) s).1 next := by
  obtain ⟨ps, eq, ex⟩ := shrinkR src (components path prefixes.isEmpty) eligible ns prefixes s []
  simp [answerM,answerMDirs,StateT.run,eq] at h
  obtain ⟨_,head,tail⟩ := ex w next [] (by simpa using h)
  cases tail; exact head

theorem targetM (path : ByteArray) (eligible : ByteArray → m Bool) (s : σ) (ns prefixes : List ByteArray) :
    let (path',t,_) := answerM eligible s path ns prefixes
    (path',t) = run (shrink eligible path ns prefixes) s := by
  obtain ⟨_,eq,_⟩ := shrinkR path (components path prefixes.isEmpty) eligible ns prefixes s []
  simp only [answerMDirs,StateT.run,eq,List.append_nil,List.reverse_reverse]; rfl


def answer (eligible : ByteArray → Bool) (path : ByteArray) (ns prefixes : List ByteArray) :=
  let (bytes, _, calls) := answerM (m := Id) eligible () path ns prefixes
  (bytes,calls)

theorem selected (src path : ByteArray) (eligible : ByteArray → Bool) (ns prefixes : List ByteArray)
    (h : Opened src (answer eligible path ns prefixes).2 w next) :
    shrink (fun p => provider src p none) path ns prefixes none w = .ok (shrink (m := Id) eligible path ns prefixes) next :=
  selectedM (m := Id) src path eligible () ns prefixes h

theorem target (path : ByteArray) (eligible : ByteArray → Bool) (ns prefixes : List ByteArray) :
    (answer eligible path ns prefixes).1 = shrink (m := Id) eligible path ns prefixes :=
  congrArg Prod.fst (targetM (m := Id) path eligible () ns prefixes)
end Recorded
