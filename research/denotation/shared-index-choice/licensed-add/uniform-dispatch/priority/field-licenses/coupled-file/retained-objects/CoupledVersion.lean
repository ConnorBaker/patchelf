import Patchelf.Elf.MappedPathSet
open Patchelf Elf ClassView StoredNeeded PathVersionNeeds
namespace StoredPreflight
local instance : ReflBEq ByteArray where
  rfl := by intro a; change (a.data == a.data) = true; exact beq_self_eq_true _
deriving instance ReflBEq for VersionReference.Request, VersionReference.Binding, PathVersionNeeds.Import
private theorem noneEntries {xs : List α} {f : α → Except String (Option β)}
    (empty : ∀ x ∈ xs, f x = .ok none) : xs.filterMapM f = .ok [] := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp [List.filterMapM_cons,empty a (by simp),ih (fun x h => empty x (by simp [h])),Bind.bind,Except.bind]

theorem listEntries {xs : List α} {f : α → Except String β} {g : α → β}
    (hit : ∀ x ∈ xs, f x = .ok (g x)) : xs.mapM f = .ok (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp [List.mapM_cons,hit a (by simp),ih (fun x h => hit x (by simp [h])),Bind.bind,Except.bind,Pure.pure,Except.pure]

abbrev EmptyRoles (s : PathNameSource) :=
  ∀ w ∈ s.worlds, ∀ r ∈ w.2, (r.rows.filter (·.1 == 0x6ffffffe)).isEmpty = true ∧ r.uses.isEmpty = true
abbrev EmptySections (v : View) := ∀ x ∈ v.sections.zipIdx.toList, x.1.kind ≠ 0x6ffffffe

theorem noLinkedVersions (data : ByteArray) (v : View) (absent : EmptySections v) :
    sections data v = .ok [] := by
  simp only [sections,sectionsWith,Array.toList_filterMapM]
  apply noneEntries
  rintro ⟨s,i⟩ h
  simp [absent (s,i) h, pure, Except.pure]

def emptyWorlds (s : PathNameSource) (x : α) := s.worlds.map fun (page,rs) => (page,rs.map fun _ => x)

theorem noVersions (data : ByteArray) (s : PathNameSource) (secs : EmptySections s.view) (absence : EmptyRoles s) :
    atSource data s = .ok ([],emptyWorlds s ([] : List Demand)) := by
  simp only [atSource,noLinkedVersions data s.view secs,bind,pure,Except.bind,Except.pure]
  have h : s.worlds.mapM (fun (page, rs) => do return (page, ← rs.mapM (role data s.view))) =
      Except.ok (ε:=String) (emptyWorlds s ([] : List Demand)) := by
    apply listEntries
    rintro ⟨page,rs⟩ w
    have each : rs.mapM (role data s.view) = .ok (rs.map fun _ => []) := by
      apply listEntries
      intro r hr
      simp [role,MappedRequirements.demandRows,(absence (page,rs) w r hr).1,bind,pure,Except.bind,Except.pure]
    simp [each,bind,pure,Except.bind,Except.pure]
  exact congrArg (fun ws : Except String _ => do return (([] : List (List Demand)), ← ws)) h

private theorem emptyImportsAt (data : ByteArray) (v : View) (rs : List PathNameRole)
    (absence : ∀ r ∈ rs, r.uses.isEmpty = true) :
    (rs.zip (rs.map fun _ => ([] : List Demand))).mapM
      (fun (r,req) => roleImports data v r req) = .ok (rs.map fun _ => (#[] : Imports)) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have head : roleImports data v r [] = .ok #[] := by
      simp [roleImports,absence r (by simp),pure,Except.pure]
    have tail := ih (fun a h => absence a (by simp [h]))
    simp only [List.map_cons,List.zip_cons_cons,List.mapM_cons,head,tail]
    rfl

theorem noImports (data : ByteArray) (s : PathNameSource) (absence : EmptyRoles s) :
    importsAt data s ([],emptyWorlds s ([] : List Demand)) = .ok (emptyWorlds s (#[] : Imports)) := by
  unfold importsAt emptyWorlds
  generalize hw : s.worlds = ws at *
  replace absence : ∀ w ∈ ws, ∀ r ∈ w.2, r.uses.isEmpty = true := by
    subst ws; exact fun w hw r hr => (absence w hw r hr).2
  clear hw
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    cases w with
    | mk page rs =>
      have head := emptyImportsAt data s.view rs (absence (page,rs) (by simp))
      have tail := ih (fun a h => absence a (by simp [h]))
      simp only [List.map_cons,List.zip_cons_cons,List.mapM_cons,head,tail]
      rfl

def worldShape (s : PathNameSource) := s.worlds.map fun (p,rs) => (p,rs.length)

theorem worldEq (x : α) (s t : PathNameSource) (shape : worldShape t = worldShape s) :
    emptyWorlds t x = emptyWorlds s x := by
  simpa [worldShape,emptyWorlds,List.map_map,List.map_const',Function.comp_def] using
    congrArg (List.map (fun k : Nat × Nat => (k.1,List.replicate k.2 x))) shape

theorem shape_of_effect (raw : ByteArray) (effect : MappedPathSet.normalize t.meaning = MappedPathSet.setMeaning s.meaning raw false) :
    worldShape t = worldShape s := by
  have shape := congrArg (fun m : PathNameMeaning => m.symbols.2.map fun k => (k.1,k.2.length)) effect
  simpa [worldShape,PathNameSource.meaning,MappedPathSet.normalize,MappedPathSet.setMeaning,MappedPathSet.requestMeaning,
    MappedPathSet.mapStrings,List.map_map,Function.comp_def] using shape

theorem plainVersions (src out : ByteArray) (s t : PathNameSource)
    (old : EmptyRoles s) (freshSec : EmptySections t.view) (sec : EmptySections s.view)
    (newRoles : EmptyRoles t) (layout : worldShape t = worldShape s) :
    PathVersionNeeds.check src s out t = .ok () := by
  have first := noVersions src s sec old
  have second := noVersions out t freshSec newRoles
  have im := noImports out t newRoles
  have deq := worldEq ([] : List Demand) s t layout
  have ieq := worldEq (#[] : Imports) s t layout
  rw [deq] at second im
  rw [ieq] at im
  simp [PathVersionNeeds.check,first,second,compareReadings,noImports src s old,im,need,bind,pure,Except.bind,Except.pure]
end StoredPreflight

namespace CoupledVersion
open Patchelf Elf ClassView StoredPreflight

/-- Only the projected section kinds, selected role rows and acquired uses are inspected. -/
def profile (s : PathNameSource) : Except String (PLift (EmptySections s.view ∧ EmptyRoles s)) := do
  if hs : s.view.sections.zipIdx.toList.all (fun a => a.1.kind != 0x6ffffffe) = true then
    if hr : s.worlds.all (fun w => w.2.all fun r =>
        (r.rows.filter (·.1 == 0x6ffffffe)).isEmpty && r.uses.isEmpty) = true then
      return ⟨⟨fun a h => by simpa using List.all_eq_true.mp hs a h,
        fun w hw r h => Bool.and_eq_true_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp hr w hw) r h)⟩⟩
    else throw "registered VERNEED or versioned relocation uses"
  else throw "registered section VERNEED"

/-- The source/effect caller supplies two elected role structures. Their version
    equations hold for every backing image with those fields. -/
def checked (src out : ByteArray) (s t : PathNameSource) :
    Except String (PLift (PathVersionNeeds.check src s out t = .ok ())) := do
  let ⟨ls,lr⟩ ← profile s
  let ⟨rs,rr⟩ ← profile t
  if h : worldShape t = worldShape s then
    return ⟨plainVersions src out s t lr rs ls rr h⟩
  else throw "registered version page/role shape changed"
end CoupledVersion
#print axioms CoupledVersion.checked
