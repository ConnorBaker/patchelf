import Patchelf.Elf.ClassCacheNotes
namespace Patchelf.Research.CacheOmit
open Elf Elf.ClassView
abbrev Row := Nat → Slot → Nat
def dropRow (p : Row) (n i : Nat) (k : Slot) := if i == n && k == .kind then 0 else p i k
@[simp] private theorem kind_self : (Slot.kind == Slot.kind) = true := rfl
private theorem elsewhere (h : i ≠ n) : dropRow p n i = p i := by funext k; simp [dropRow,h]
private theorem loads (xs : List Nat) (kind : p n .kind = 4) :
    ((xs.map (dropRow p n)).filter (fun r => r .kind == 1)) =
    ((xs.map p).filter (fun r => r .kind == 1)) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    by_cases h : i = n
    · subst i; simp [List.map_cons,dropRow,kind,ih]
    · simp only [List.map_cons,List.filter_cons,elsewhere h,ih]

private theorem explicit (xs : List Nat) (kind : p n .kind = 4) :
    ((xs.map (dropRow p n)).findSomeRev? (fun r => if r .kind == 6 then some (r .address) else none)) =
    ((xs.map p).findSomeRev? (fun r => if r .kind == 6 then some (r .address) else none)) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    by_cases h : i = n
    · subst i; simp only [List.map_cons,List.findSomeRev?,ih]; simp [dropRow,kind]
    · simp only [List.map_cons,List.findSomeRev?,ih,elsewhere h]

theorem worlds_drop (v : View) (kind : p n .kind = 4) :
    phtWorlds v (dropRow p n) use = phtWorlds v p use := by
  simp only [phtWorlds,loads _ kind,glibcPhtAddress,explicit _ kind]

private abbrev Result (α : Type) := Except String α

private def project (f : α → β) : ForInStep α → ForInStep β
  | .done a => .done (f a)
  | .yield a => .yield (f a)

private theorem transport (xs : List α) (f : α → β → Result (ForInStep β))
    (g : α → γ → Result (ForInStep γ)) (proj : β → γ)
    (step : ∀ i a b, f i a = .ok b → g i (proj a) = .ok (project proj b)) (a b)
    (h : forIn xs a f = .ok b) : forIn xs (proj a) g = .ok (proj b) := by
  induction xs generalizing a b with
  | nil => simpa using congrArg (Except.map proj) h
  | cons i xs ih =>
    rw [List.forIn_cons] at h ⊢
    cases e : f i a with
    | error msg => simp [e,bind,Except.bind] at h
    | ok st =>
      rw [step _ _ _ e]
      cases st with
      | done z => simp [e,bind,Except.bind,pure,Except.pure] at h; subst b; rfl
      | yield z => exact ih _ _ (by simpa [e,bind,Except.bind] using h)

private def pushArea (size i len align : Nat) (one : Bool) (origin : Nat) (a : List RuntimeNoteArea) :
    Result (ForInStep (List RuntimeNoteArea)) := do
  let span := Span.mk origin len
  need (span.within size) "mapped NOTE file origin outside the file"
  return .yield (⟨i,span,align,one⟩ :: a)

private def keep (n : Nat) (a : List RuntimeNoteArea) := a.filter (fun x => x.segment != n)

private def cover (p : Row) (num : Nat) (r : Slot → Nat) :=
  (List.range num).any fun j => p j .kind == 1 && p j .address ≤ r .address &&
    r .address+r .memorySize ≤ p j .address+p j .memorySize

private def visit (p : Row) (num size : Nat) (worlds : List (List LoadPages)) (i : Nat) (a : List RuntimeNoteArea) :
    Result (ForInStep (List RuntimeNoteArea)) := do
  let r := p i
  if r .kind != 4 || r .memorySize < 12 then return .yield a
  let align := max 4 (r .alignment)
  if align &&& (align-1) != 0 then return .yield a
  if cover p num r then
    let os ← worlds.mapM fun ls => do
      let some o := pageOrigin ls ⟨r .address,r .memorySize⟩ | throw "mapped NOTE lacks a complete file origin"
      return o
    let ds := os.eraseDups
    let b ← forIn ds a (fun o acc => pushArea size i (r .memorySize) align (ds.length == 1) o acc)
    return .yield b
  else return .yield a

private theorem as_loop (v : View) :
    noteAreasIn v size p worlds = (do
      let a ← forIn (List.range v.segments.size) [] (fun i a => visit p v.segments.size size worlds i a)
      return a.reverse) := by
  simp [noteAreasIn,visit,cover,pushArea,Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,List.range_eq_range']
  rfl

private theorem cover_eq (kind : p n .kind = 4) :
    cover (dropRow p n) num r = cover p num r := by
  unfold cover
  congr 1
  funext j
  by_cases e : j = n
  · subst j; simp [dropRow,kind]
  · rw [elsewhere e]

private def noPush (_ : Nat) (a : List RuntimeNoteArea) : Result (ForInStep (List RuntimeNoteArea)) :=
  .ok (.yield a)

private theorem skip_loop (xs : List Nat) (a : List RuntimeNoteArea) : forIn xs a noPush = .ok a := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simpa [List.forIn_cons,noPush,bind,Except.bind] using ih

private theorem pushed (xs : List Nat) (ok : forIn xs a (pushArea size i len align one) = .ok z) :
    (if i=n then .ok (keep n a) else forIn xs (keep n a) (pushArea size i len align one)) =
      .ok (keep n z) := by
  let g := if i=n then noPush else pushArea size i len align one
  have h := transport xs (pushArea size i len align one) g (keep n) (fun o acc st e => by
    unfold pushArea at e
    cases b : need ((Span.mk o len).within size) "mapped NOTE file origin outside the file" with
    | error msg => simp [b,bind,Except.bind] at e
    | ok u =>
      simp [b,bind,Except.bind,pure,Except.pure] at e
      subst st
      by_cases c : i=n <;> simp [g,c,noPush,project,keep,pushArea,b,bind,Except.bind,pure,Except.pure]) _ _ ok
  by_cases c : i=n <;> simpa [g,c,skip_loop] using h

private theorem visit_drop (kind : p n .kind = 4)
    (ok : visit p num size worlds i a = .ok st) :
    visit (dropRow p n) num size worlds i (keep n a) = .ok (project (keep n) st) := by
  unfold visit at ok ⊢
  simp only [cover_eq kind]
  by_cases c : i = n
  · subst i
    simp [dropRow]
    simp only [bind,Except.bind,pure,Except.pure] at ok
    repeat' split at ok
    all_goals try contradiction
    all_goals try (cases ok; rfl)
    rename_i hloop
    have e := pushed (n := n) _ hloop
    rw [← Except.ok.inj ok]
    simp at e
    simp [project,pure,Except.pure,e]
  · rw [elsewhere c]
    simp only [bind,Except.bind,pure,Except.pure] at ok ⊢
    repeat' split at ok
    all_goals try contradiction
    all_goals try (cases ok; simp_all [project])
    rename_i hloop
    have e := pushed (n := n) _ hloop
    simp only [if_neg c] at e
    rw [e]
    split <;> simp_all <;> omega


theorem areas_drop (v : View) (kind : p n .kind = 4) (before : noteAreasIn v size p worlds = .ok areas) :
    noteAreasIn v size (dropRow p n) worlds = .ok (areas.filter (fun a => a.segment != n)) := by
  rw [as_loop] at before ⊢
  cases e : forIn (List.range v.segments.size) [] (visit p v.segments.size size worlds) with
  | error msg => simp [e,bind,Except.bind] at before
  | ok a =>
    have lower := transport _ (visit p v.segments.size size worlds)
      (visit (dropRow p n) v.segments.size size worlds) (keep n)
      (fun i _ _ => visit_drop (i := i) kind) [] a e
    simp [e,bind,Except.bind,pure,Except.pure] at before
    subst areas
    have hh : forIn (List.range v.segments.size) [] (visit (dropRow p n) v.segments.size size worlds) = Except.ok (keep n a) := lower
    simp [hh,bind,Except.bind,pure,Except.pure,keep,List.filter_reverse]
#print axioms worlds_drop
#print axioms areas_drop
end Patchelf.Research.CacheOmit
