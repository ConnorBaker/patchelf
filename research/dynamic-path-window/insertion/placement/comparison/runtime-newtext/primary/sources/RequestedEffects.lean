import VersionNeedReader
namespace ElfDenotation.RequestedEffects
open Growth LocalRoles LocalRoles.RoleCore

/-- Requested path mode, with no chosen storage, placement or LOAD policy. -/
inductive PathMode where
  | rpath
  | runpath
  deriving DecidableEq

def PathMode.tag : PathMode → Nat
  | .rpath => 15
  | .runpath => 29

inductive Request where
  | setPath (mode : PathMode) (text : Text)
  | removePath
  | replaceNeededMap (replacements : SimultaneousNeeded.Replacements)

/-- One ordered action: replace present paths, prepend an absent replacement, or remove all.
The retained constructor uses only source items and erased nonpath evidence. -/
def pathActionCore (path : α → Bool) (keep : ∀ x, path x = false → β)
    (replacement : Option β) : List α → Bool × List β
  | [] => (false,[])
  | x::xs =>
    let tail := pathActionCore path keep replacement xs
    if selected : path x = true then (true,replacement.toList ++ tail.2)
    else (tail.1,keep x (Bool.eq_false_iff.mpr selected)::tail.2)

def pathAction (path : α → Bool) (keep : ∀ x, path x = false → β)
    (replacement : Option β) (xs : List α) : List β :=
  let result := pathActionCore path keep replacement xs
  if result.1 then result.2 else replacement.toList ++ result.2

theorem pathActionCore_map (p : α → Bool) (q : α' → Bool)
    (keep : ∀ x, p x = false → β) (keep' : ∀ x, q x = false → β')
    (f : α → α') (g : β → β') (hp : ∀ x, q (f x) = p x)
    (hk : ∀ x h, keep' (f x) (by rw [hp]; exact h) = g (keep x h))
    (replacement : Option β) (xs : List α) :
    pathActionCore q keep' (replacement.map g) (xs.map f) =
      let result := pathActionCore p keep replacement xs
      (result.1,result.2.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : p x <;>
      simp [pathActionCore, hp, h, ih, hk, List.map_append, Option.toList_map]

theorem pathAction_map (p : α → Bool) (q : α' → Bool)
    (keep : ∀ x, p x = false → β) (keep' : ∀ x, q x = false → β')
    (f : α → α') (g : β → β') (hp : ∀ x, q (f x) = p x)
    (hk : ∀ x h, keep' (f x) (by rw [hp]; exact h) = g (keep x h))
    (replacement : Option β) (xs : List α) :
    pathAction q keep' (replacement.map g) (xs.map f) =
      (pathAction p keep replacement xs).map g := by
  rw [pathAction, pathActionCore_map p q keep keep' f g hp hk]
  simp only [pathAction]
  split <;> simp_all [List.map_append, Option.toList_map]

theorem pathAction_retained (p : α → Bool) (keep : ∀ x, p x = false → β)
    (replacement : Option β) (q : β → Bool) (R : α → β → Prop)
    (kept : ∀ x h, q (keep x h) = false ∧ R x (keep x h))
    (replacementPath : ∀ y ∈ replacement.toList, q y = true) (xs : List α) :
    List.Forall₂ R (xs.filter fun x => !p x)
      ((pathAction p keep replacement xs).filter fun y => !q y) := by
  have noReplacement : (replacement.toList.filter fun y => !q y) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro y hy
    simp [replacementPath y hy]
  have core : List.Forall₂ R (xs.filter fun x => !p x)
      ((pathActionCore p keep replacement xs).2.filter fun y => !q y) := by
    induction xs with
    | nil => exact .nil
    | cons x xs ih =>
      cases h : p x with
      | false =>
        simpa [pathActionCore, h, (kept x h).1] using
          List.Forall₂.cons (kept x h).2 ih
      | true => simpa [pathActionCore, h, List.filter_append, noReplacement] using ih
  dsimp only [pathAction]
  split <;> simpa [List.filter_append, noReplacement] using core

def isPath (decl : NeededMeaning.Decl) : Bool := decl.1 == 15 || decl.1 == 29
def paths (decls : List NeededMeaning.Decl) := decls.filter isPath
def erasePaths (decls : List NeededMeaning.Decl) := decls.filter (fun d => !isPath d)

/-- Deliberately bounded path profile: no implicit policy for duplicate/both-mode tags. -/
def InputShape (before : List NeededMeaning.Decl) : Prop := (paths before).length ≤ 1
instance (before : List NeededMeaning.Decl) : Decidable (InputShape before) :=
  inferInstanceAs (Decidable ((paths before).length ≤ 1))

/-- Ensures one requested path, allowing insertion anywhere among retained declarations.
    This does not specify storage indices or numerical dynamic-field preservation. -/
def PathEffect (mode : PathMode) (text : Text) (before after : List NeededMeaning.Decl) : Prop :=
  InputShape before ∧ paths after = [(mode.tag,some text)] ∧ erasePaths after = erasePaths before

def replaceDecl (replacements : SimultaneousNeeded.Replacements) (decl : NeededMeaning.Decl) : NeededMeaning.Decl :=
  (decl.1,if decl.1 == 1 then decl.2.map replacements.replace else decl.2)

/-- Requested names only, grounded in the existing actual version-aware reader.
    Both operations use this explicit profile; it is not a universal RUNPATH prerequisite.
    This fragment is NOT a safety/frame/reference contract, availability predicate or constructor. -/
def Effect (request : Request) (before : VersionNeed.Reader.View source)
    (after : VersionNeed.Reader.View target) : Prop :=
  let old := NeededMeaning.declarations (key before.role)
  let fresh := NeededMeaning.declarations (key after.role)
  match request with
  | .setPath mode text => PathEffect mode text old fresh ∧ after.meaning = before.meaning
  | .removePath => fresh = erasePaths old ∧ after.meaning = before.meaning
  | .replaceNeededMap replacements =>
      fresh = old.map (replaceDecl replacements) ∧ after.meaning = VersionNeed.apply replacements before.meaning

instance (request : Request) (before : VersionNeed.Reader.View source)
    (after : VersionNeed.Reader.View target) : Decidable (Effect request before after) := by
  cases request <;> dsimp [Effect,PathEffect,InputShape] <;> infer_instance

private theorem length_split (decls : List NeededMeaning.Decl) :
    (paths decls).length+(erasePaths decls).length = decls.length := by
  induction decls with
  | nil => rfl
  | cons d ds ih =>
    by_cases selected : isPath d = true
    · have yesPath : paths (d::ds) = d::paths ds := by simp [paths,selected]
      have noOther : erasePaths (d::ds) = erasePaths ds := by simp [erasePaths,selected]
      rw [yesPath,noOther,List.length_cons,List.length_cons]
      omega
    · have no : isPath d = false := Bool.eq_false_iff.mpr selected
      have noPath : paths (d::ds) = paths ds := by simp [paths,no]
      have yesOther : erasePaths (d::ds) = d::erasePaths ds := by simp [erasePaths,no]
      rw [noPath,yesOther,List.length_cons,List.length_cons]
      omega

/-- Absent-path insertion genuinely changes logical dynamic-table shape. -/
theorem absent_path_length (effect : PathEffect mode text before after) (absent : paths before = []) :
    after.length = before.length+1 := by
  have old := length_split before
  have fresh := length_split after
  rw [absent] at old
  rw [effect.2.1,effect.2.2] at fresh
  simp only [List.length_nil,List.length_cons] at old fresh
  omega

/-- Equal text does not permit byte/observation identity when the requested mode differs. -/
theorem opposite_mode_not_identity (different : oldMode ≠ mode)
    (present : paths before = [(oldMode.tag,some text)])
    (effect : PathEffect mode text before after) : after ≠ before := by
  intro same
  subst after
  have tags : mode.tag = oldMode.tag := by
    exact (congrArg Prod.fst (List.cons.inj (present.symm.trans effect.2.1)).1).symm
  cases mode <;> cases oldMode <;> simp_all [PathMode.tag]

#print axioms absent_path_length
#print axioms opposite_mode_not_identity
end ElfDenotation.RequestedEffects
