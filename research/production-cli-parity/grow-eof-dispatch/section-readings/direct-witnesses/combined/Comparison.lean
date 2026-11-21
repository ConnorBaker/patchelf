import Historical
namespace Patchelf.Elf.NeededReplacement.SearchComparison
open ClassView StoredNeeded MappedRequirements
abbrev Input := MixedPathChoices
def scan (src : ByteArray) (p : Input) : Except String Words := do
  for x in p.left do
    for y in p.right do
      let paths := x ++ y
      if !(decide (Licensed src paths p.reads)) then continue
      let poolAfter := fun (w : Span) => (⟨Array.ofFn fun i : Fin w.len =>
        (assigned paths (w.pos+i.val)).getD (src[w.pos+i.val]?.getD 0)⟩ : ByteArray)
      let candidates := (p.m.sites.zip p.areas).map fun (site,area) => {site with pool := ⟨poolAfter area⟩}
      if let .ok (some (_,ws)) := planPathIndices p.m.format src .empty candidates p.m.allowed paths p.reads p.m.goals then
        return ws
  throw "no compatible joint path and provider spelling"


private theorem bindJoin {q : Except String α} {a b : α → Except String β}
    (h : ∀ x, a x = b x) : (q >>= a) = (q >>= b) := congrArg (q >>= ·) (funext h)
set_option linter.unusedSimpArgs false
set_option smartUnfolding false
set_option maxRecDepth 5000
set_option maxHeartbeats 1000000
theorem factor (src text pairs s protect) :
    historical src text pairs s protect = (mixedPathChoices src text pairs s protect >>= scan src) := by
  unfold historical mixedPathChoices
  simp only [bind_assoc, pure_bind]
  iterate 3 (apply bindJoin; intro)
  rename_i dyn
  cases hs : s.view.sections[dyn.link]? with
  | none => rfl
  | some st =>
    simp only [bind_assoc, pure_bind]
    iterate 6 (apply bindJoin; intro)
    rename_i gathered _ _
    generalize gathered.snd.eraseDups = l
    cases l with
    | nil => rfl
    | cons a tail =>
      cases tail with
      | nil => rfl
      | cons b tail =>
        cases tail with
        | cons _ _ => rfl
        | nil =>
          simp only [bind_assoc,pure_bind]
          cases protect <;> simp only [Bool.false_eq_true,↓reduceIte,bind_assoc,pure_bind] <;> repeat' (apply bindJoin; intro)
          all_goals rfl


def projected (p : Input) (src : ByteArray) (paths : Words) :=
  (p.m.sites.zip p.areas).map fun (site,w) => { site with pool := ⟨⟨Array.ofFn fun i : Fin w.len =>
    (assigned paths (w.pos+i.val)).getD (src[w.pos+i.val]?.getD 0)⟩⟩ }

private def hit (p : Input) (src : ByteArray) (x y : Words) : Option Words :=
  if Licensed src (x++y) p.reads then
    match planPathIndices p.m.format src .empty (projected p src (x++y)) p.m.allowed (x++y) p.reads p.m.goals with
    | .ok (some (_,ws)) => some ws
    | _ => none
  else none

private abbrev State := MProd (Option Words) PUnit
private def step : Option Words → ForInStep State
  | none => .yield ⟨none,PUnit.unit⟩
  | some w => .done ⟨some w,PUnit.unit⟩

private theorem loopEq {f : α → State → Except String (ForInStep State)} (xs : List α)
    (test : α → Option Words) (h : ∀ x, f x ⟨none,PUnit.unit⟩ = .ok (step (test x))) :
    forIn xs ⟨none,PUnit.unit⟩ f = .ok ⟨xs.findSome? test,PUnit.unit⟩ := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.forIn_cons, h]
    cases ha : test a <;> simp [ha, step, List.findSome?_cons, Bind.bind, Except.bind, ih, pure, Except.pure]

private theorem scan_eq (p : Input) (src : ByteArray) :
    scan src p = (match p.left.findSome? (fun x => p.right.findSome? (hit p src x)) with
      | none => .error "no compatible joint path and provider spelling" | some ws => .ok ws) := by
  unfold scan
  rw [loopEq p.left (fun x => p.right.findSome? (hit p src x)) (by
    intro x
    rw [loopEq p.right (hit p src x) (by
      intro y
      by_cases lic : Licensed src (x++y) p.reads
      · simp only [lic,decide_true,Bool.not_true,Bool.false_eq_true,if_false,pure_bind]
        unfold hit; simp only [lic,if_true]
        change (match planPathIndices p.m.format src .empty (projected p src (x++y)) p.m.allowed (x++y) p.reads p.m.goals with
          | .ok (some (_,w)) => pure (ForInStep.done (⟨some w,PUnit.unit⟩ : State))
          | _ => pure (ForInStep.yield (⟨none,PUnit.unit⟩ : State))) = _
        generalize planPathIndices p.m.format src .empty (projected p src (x++y)) p.m.allowed (x++y) p.reads p.m.goals = z
        cases z with
        | error _ => rfl
        | ok o => cases o with
          | none => rfl
          | some w => cases w; rfl
      · simp [lic,hit,step,pure,Except.pure])]
    dsimp only
    cases p.right.findSome? (hit p src x) <;> rfl)]
  cases p.left.findSome? (fun x => p.right.findSome? (hit p src x)) <;> rfl

theorem same : @historical = @mixedPathPlan := by
  funext src text pairs s protect
  rw [factor]
  unfold mixedPathPlan
  apply bindJoin
  intro p
  rw [scan_eq]
  change (match p.left.findSome? (fun x => p.right.findSome? (hit p src x)) with | none => _ | some ws => Except.ok ws) =
    (match p.left.findSome? (fun x => p.right.findSome? (hit p src x)) with | some ws => pure ws | _ => throw _)
  cases p.left.findSome? (fun x => p.right.findSome? (hit p src x)) <;> rfl
theorem same_spelling : @historicalSpelling = @mixedPathSpelling := by
  unfold historicalSpelling mixedPathSpelling
  rw [same]
  rfl
#print axioms same_spelling
end Patchelf.Elf.NeededReplacement.SearchComparison
