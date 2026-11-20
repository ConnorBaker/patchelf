import Patchelf.Elf.ShrinkPath
namespace Patchelf.Research.Shrink
open Patchelf.Elf
abbrev State := MProd (List ByteArray) ByteArray

def relative (dir : ByteArray) : Bool := !dir.isEmpty && dir[0]? != some 47
def eligible (prefixes : List ByteArray) (dir : ByteArray) : Bool :=
  !relative dir && (prefixes.isEmpty || prefixes.any (fun p => dir.extract 0 p.size == p))
def append (out dir : ByteArray) := if out.isEmpty then dir else out.push 58 ++ dir
/-- Pure elimination of dependency occurrences already supplied by this directory. -/
def misses (answer : ByteArray → Bool) (dir : ByteArray) (pending : List ByteArray) :=
  pending.filter fun name => !answer (dir.push 47 ++ name)
def next (answer : ByteArray → Bool) (prefixes : List ByteArray) (dir : ByteArray) (s : State) : State :=
  if eligible prefixes dir then
    let rest := misses answer dir s.1
    ⟨rest, if rest.length < s.1.length then append s.2 dir else s.2⟩
  else ⟨s.1, if relative dir then append s.2 dir else s.2⟩
/-- Ordered stable resolution; the same byte rendering retains empty-component behavior. -/
def resolution (answer : ByteArray → Bool) (prefixes dirs : List ByteArray) (needed : List ByteArray) : ByteArray :=
  (dirs.foldl (fun s dir => next answer prefixes dir s) ⟨needed,ByteArray.empty⟩).2
/-- Only the still-unresolved occurrences at each eligible directory are queried. -/
def reached (answer : ByteArray → Bool) (prefixes : List ByteArray) : List ByteArray → State → List ByteArray
  | [], _ => []
  | dir::dirs, s => (if eligible prefixes dir then s.1.map (fun n => dir.push 47 ++ n) else []) ++
      reached answer prefixes dirs (next answer prefixes dir s)

def step (probe : ByteArray → Except ε Bool) (prefixes : List ByteArray) (dir : ByteArray) (s : State) : Except ε (ForInStep State) := do
  if eligible prefixes dir then
    let rest ← s.1.filterM fun name => return !(← probe (dir.push 47 ++ name))
    return .yield ⟨rest, if rest.length < s.1.length then append s.2 dir else s.2⟩
  else return .yield ⟨s.1, if relative dir then append s.2 dir else s.2⟩

theorem select_loop (probe : ByteArray → Except ε Bool) (dirs prefixes needed : List ByteArray) :
    ShrinkPath.select probe dirs prefixes needed =
      (do let s ← forIn dirs ⟨needed,ByteArray.empty⟩ (step probe prefixes); return s.2) := by
  unfold ShrinkPath.select
  dsimp only
  apply congrArg (fun action : Except ε State => action >>= fun s => pure s.2)
  apply congrArg (fun f : ByteArray → State → Except ε (ForInStep State) =>
    forIn dirs (⟨needed, ByteArray.empty⟩ : State) f)
  funext dir s
  rcases s with ⟨pending,out⟩
  unfold step eligible relative append
  dsimp only
  split
  · cases reads : pending.filterM (fun name => return !(← probe (dir.push 47 ++ name))) with
    | error err => rfl
    | ok rest =>
      dsimp only [Bind.bind, Except.bind, Functor.map, Except.map, pure, Except.pure]
      by_cases keep : rest.length < pending.length <;> simp [keep]
  · split <;> rfl

private theorem filter_stable (probe : α → Except ε Bool) (answer : α → Bool) (xs : List α)
    (stable : ∀ x ∈ xs, probe x = .ok (answer x)) :
    xs.filterM probe = .ok (xs.filter answer) := by
  have aux : ∀ (xs acc : List α), (∀ x ∈ xs, probe x = .ok (answer x)) →
      List.filterAuxM probe xs acc = .ok ((xs.filter answer).reverse ++ acc) := by
    intro xs
    induction xs with
    | nil => intro acc h; rfl
    | cons x xs ih =>
      intro acc h
      simp only [List.filterAuxM, h x (by simp), Bind.bind, Except.bind]
      cases value : answer x <;>
        simpa [value, List.reverse_cons] using ih (if answer x then x::acc else acc) (by simp_all)
  unfold List.filterM
  rw [aux xs [] stable]
  simp only [List.append_nil]
  change (Except.ok ((xs.filter answer).reverse.reverse) : Except ε (List α)) = _
  simp

theorem step_stable (probe : ByteArray → Except ε Bool) (answer : ByteArray → Bool)
    (prefixes : List ByteArray) (dir : ByteArray) (s : State)
    (stable : ∀ f ∈ (if eligible prefixes dir then s.1.map (fun n => dir.push 47 ++ n) else []),
      probe f = .ok (answer f)) :
    step probe prefixes dir s = .ok (.yield (next answer prefixes dir s)) := by
  unfold step next
  split
  · rw [filter_stable (fun n => return !(← probe (dir.push 47 ++ n)))
        (fun n => !answer (dir.push 47 ++ n)) s.1 (by
          intro x hx
          have h := stable (dir.push 47 ++ x) (by
            simp_all only [↓reduceIte, List.mem_map]
            exact ⟨x,hx,rfl⟩)
          simp only [h]
          rfl)]
    rfl
  · rfl

/-- Reached-probe stability is sufficient; no condition mentions unread files. -/
theorem loop_stable (probe : ByteArray → Except ε Bool) (answer : ByteArray → Bool)
    (prefixes dirs : List ByteArray) (s : State)
    (stable : ∀ f ∈ reached answer prefixes dirs s, probe f = .ok (answer f)) :
    forIn dirs s (step probe prefixes) =
      .ok (dirs.foldl (fun s dir => next answer prefixes dir s) s) := by
  induction dirs generalizing s with
  | nil => rfl
  | cons dir dirs ih =>
    have here := step_stable probe answer prefixes dir s (fun f hf =>
      stable f (List.mem_append_left _ hf))
    rw [List.forIn_cons, here]
    exact ih (next answer prefixes dir s) (fun f hf =>
      stable f (List.mem_append_right _ hf))

theorem select_useful (probe : ByteArray → Except ε Bool) (answer : ByteArray → Bool)
    (dirs prefixes needed : List ByteArray)
    (stable : ∀ f ∈ reached answer prefixes dirs ⟨needed,ByteArray.empty⟩, probe f = .ok (answer f)) :
    ShrinkPath.select probe dirs prefixes needed = .ok (resolution answer prefixes dirs needed) := by
  rw [select_loop, loop_stable probe answer prefixes dirs _ stable]
  rfl

/-- Remaining occurrences are precisely those with no eligible earlier provider. -/
theorem remaining (answer : ByteArray → Bool) (prefixes dirs : List ByteArray) (s : State) :
    (dirs.foldl (fun s dir => next answer prefixes dir s) s).1 =
      s.1.filter (fun name => !(dirs.any fun dir => eligible prefixes dir && answer (dir.push 47 ++ name))) := by
  induction dirs generalizing s with
  | nil => simp only [List.foldl_nil, List.any_nil, Bool.not_false]; exact (List.filter_eq_self.mpr (by simp)).symm
  | cons dir dirs ih =>
    simp only [List.foldl_cons, ih]
    unfold next
    split <;> simp_all [misses, List.filter_filter, Bool.not_or, Bool.and_comm]

/-- A directory contributes exactly when it supplies an occurrence not supplied earlier.
    Earlier relative or prefix-excluded directories are not providers. -/
theorem contributes (answer : ByteArray → Bool) (prefixes earlier : List ByteArray)
    (needed : List ByteArray) (dir : ByteArray) :
    (misses answer dir (earlier.foldl (fun s d => next answer prefixes d s)
      (⟨needed,ByteArray.empty⟩ : State)).1).length <
      (earlier.foldl (fun s d => next answer prefixes d s) (⟨needed,ByteArray.empty⟩ : State)).1.length ↔
    ∃ name ∈ needed,
      (earlier.any fun d => eligible prefixes d && answer (d.push 47 ++ name)) = false ∧
      answer (dir.push 47 ++ name) = true := by
  rw [remaining]
  unfold misses
  rw [List.length_filter_lt_length_iff_exists]
  simp only [List.mem_filter, and_assoc]
  simp

/-- A finite stable environment check; this does not execute raw filesystem IO. -/
def admissible (probe : ByteArray → Except ε Bool) (answer : ByteArray → Bool)
    (dirs prefixes needed : List ByteArray) : Bool :=
  (reached answer prefixes dirs ⟨needed,ByteArray.empty⟩).all fun f =>
    match probe f with | .ok b => b == answer f | .error _ => false

theorem admissible_useful (probe : ByteArray → Except ε Bool) (answer : ByteArray → Bool)
    (dirs prefixes needed : List ByteArray)
    (accepted : admissible probe answer dirs prefixes needed = true) :
    ShrinkPath.select probe dirs prefixes needed = .ok (resolution answer prefixes dirs needed) := by
  apply select_useful
  intro f hf
  have checked := List.all_eq_true.mp accepted f hf
  cases value : probe f with
  | error _ => simp [value] at checked
  | ok b =>
    exact congrArg Except.ok (by simpa only [value, beq_iff_eq] using checked)

def activePath (rows : Array (Nat × ByteArray)) : Option ByteArray :=
  let last := fun tag => (rows.filter (fun (k,_) => k == tag)).back?.map Prod.snd
  (last 29).orElse (fun _ => last 15)
def dependencies (rows : Array (Nat × ByteArray)) : List ByteArray :=
  rows.toList.filterMap fun (k,s) => if k == 1 then some s else none

/-- Instantiates the law in the same role computation used by roleRequests. -/
theorem selectRole_useful (probe : ByteArray → Except ε Bool) (answer : ByteArray → Bool)
    (prefixes : List ByteArray) (rows : Array (Nat × ByteArray)) (old : ByteArray)
    (elected : activePath rows = some old)
    (accepted : admissible probe answer (ShrinkPath.components old) prefixes (dependencies rows) = true) :
    ShrinkPath.selectRole probe prefixes rows =
      .ok (some (resolution answer prefixes (ShrinkPath.components old) (dependencies rows))) := by
  have selected := admissible_useful probe answer (ShrinkPath.components old) prefixes (dependencies rows) accepted
  simp only [activePath] at elected
  simp only [ShrinkPath.selectRole, elected]
  change (do
    let result ← ShrinkPath.select probe (ShrinkPath.components old) prefixes (dependencies rows)
    pure (some result)) = _
  rw [selected]
  rfl

/-- Reached failures cannot be hidden by this certificate; unread ones need no assumptions. -/
theorem select_congr_reached (probe other : ByteArray → Except ε Bool) (answer : ByteArray → Bool)
    (dirs prefixes needed : List ByteArray)
    (stable : ∀ f ∈ reached answer prefixes dirs ⟨needed,ByteArray.empty⟩, probe f = .ok (answer f))
    (same : ∀ f ∈ reached answer prefixes dirs ⟨needed,ByteArray.empty⟩, other f = probe f) :
    ShrinkPath.select other dirs prefixes needed = ShrinkPath.select probe dirs prefixes needed := by
  rw [select_useful probe answer dirs prefixes needed stable,
    select_useful other answer dirs prefixes needed (fun f hf => (same f hf).trans (stable f hf))]

end Patchelf.Research.Shrink
