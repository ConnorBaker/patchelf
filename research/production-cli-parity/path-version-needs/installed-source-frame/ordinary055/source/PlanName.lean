import Patchelf.Elf.MappedPathSet
open Patchelf.Elf Patchelf.Elf.ClassView StoredNeeded MappedPathSet
namespace VersionSupport.PlanName
abbrev Rows := Array (Nat × Nat)
def ref (pool : ByteArray) (r : Nat × Nat) : Option (Nat × Option ByteArray) :=
  if pathStringTag r.1 then some (r.1,(StringTable.mk pool).lookup r.2) else none
def Well (pool : ByteArray) (r : Nat × Nat) := pathStringTag r.1 = true →
  ((StringTable.mk pool).lookup r.2).isSome = true ∨ r.1 = 15 ∨ r.1 = 29

theorem refs (ok : ∀ r ∈ rows, Well pool r) :
    pathRoleStrings pool rows = .ok ((rows.toList.filterMap (ref pool)).toArray) := by
  simp only [pathRoleStrings]
  rw [←Array.forIn_toList]
  let step := fun (r : Nat × Nat) (acc : PathStrings) => do
    if pathStringTag r.1 then
      let text := (StringTable.mk pool).lookup r.2
      need (text.isSome || r.1 == 15 || r.1 == 29) "invalid retained dynamic string"
      return ForInStep.yield (acc.push (r.1,text))
    return ForInStep.yield acc
  have loop (xs : List (Nat × Nat)) (h : ∀ x ∈ xs, Well pool x) (acc : PathStrings) :
      forIn xs acc step = .ok (acc ++ (xs.filterMap (ref pool)).toArray) := by
    induction xs generalizing acc with
    | nil => simp [pure,Except.pure]
    | cons x xs ih =>
      have tail := fun a => ih (fun r hr => h r (by simp [hr])) a
      have hx := h x (by simp)
      by_cases tag : pathStringTag x.1 = true
      · have yes : (((StringTable.mk pool).lookup x.2).isSome || x.1 == 15 || x.1 == 29) = true := by simpa [or_assoc] using hx tag
        have small : step x acc = .ok (.yield (acc.push (x.1,(StringTable.mk pool).lookup x.2))) := by
          simp only [step,tag,yes,need,if_true,bind,Except.bind,pure,Except.pure]
        rw [List.forIn_cons,small]
        change forIn xs _ step = _
        rw [tail]
        simp [ref,tag]
      · have small : step x acc = .ok (.yield acc) := by simp [step,tag,bind,Except.bind,pure,Except.pure]
        rw [List.forIn_cons,small]
        change forIn xs acc step = _
        rw [tail]
        simp [ref,tag]

  have run := loop rows.toList (fun r hr => ok r (Array.mem_toList_iff.mp hr)) #[]
  simp only [Array.empty_append] at run
  change (do let r ← forIn rows.toList #[] step; return r) = _
  simp [run,bind,Except.bind,pure,Except.pure]

theorem chosen (select : PathIndex.choose sites text site = some i) (member : site ∈ sites)
    (ordinary : site.counted = none) : site.pool.lookup i = some text := by
  have matched := PathIndex.choose_sound select
  unfold PathIndex.fits PathIndex.windowAccepts at matched
  obtain ⟨k,get⟩ := Array.mem_iff_getElem?.mp member
  have inWindow : (site,text) ∈ PathIndex.windows sites text site.field #[] := by
    apply Array.mem_filterMap.mpr
    apply Exists.intro (site,k)
    refine ⟨?_,?_⟩
    · simpa using (Array.mk_add_mem_zipIdx_iff_getElem? (k := 0)).mpr get
    · have yes : (site.field == site.field) = true := by
        change (site.field.pos == site.field.pos && site.field.len == site.field.len) = true
        simp
      simp [yes]
  obtain ⟨j,lt,eq⟩ := Array.mem_iff_getElem.mp inWindow
  have semantic := Array.all_eq_true.mp matched j lt
  rw [eq] at semantic
  simp only [ordinary,Site.matchesWindows_eq,decide_eq_true_eq] at semantic
  cases lookup : site.pool.lookup i <;> simp_all [Site.names]
end VersionSupport.PlanName
#print axioms VersionSupport.PlanName.refs
#print axioms VersionSupport.PlanName.chosen
namespace VersionSupport.PlanName
theorem isPath (h : pathTag t = true) : t = 15 ∨ t = 29 := by simpa [pathTag] using h
theorem isString (h : pathTag t = true) : pathStringTag t = true := by rcases isPath h with rfl|rfl <;> decide
theorem pathWell (h : pathTag t = true) : Well pool (t,i) := fun _ => Or.inr (isPath h)

theorem part {xs : List (Nat × Nat)} (clear : ∀ r ∈ xs, pathTag r.1 = false) :
    ∀ r ∈ xs.filterMap (ref pool), pathTag r.1 = false := by
  intro r h
  obtain ⟨x,hx,sel⟩ := List.mem_filterMap.mp h
  unfold ref at sel
  split at sel
  next => obtain rfl := Option.some.inj sel; exact clear x hx
  next => contradiction

def rows (pre post : List (Nat × Nat)) (tag i : Nat) : Rows :=
  (pre ++ [(tag,i)] ++ post).toArray

theorem atIndex (bits : (StringTable.mk pool).lookup i = some text)
    (path : pathTag tag = true) (old : pathTag beforeTag = true)
    (valid : ∀ r ∈ pre ++ post, Well pool r ∧ pathTag r.1 = false)
    (first : pathRoleStrings pool (rows pre post beforeTag j) = .ok before)
    (next : pathRoleStrings pool (rows pre post tag i) = .ok after) :
    before.filter (fun r => !pathTag r.1) = after.filter (fun r => !pathTag r.1) ∧
      paths after = #[(tag,some text)] := by
  have inside (t k) (ok : pathTag t = true) : ∀ r ∈ rows pre post t k, Well pool r := by
    intro r hr
    have hr' : r ∈ pre ∨ r = (t,k) ∨ r ∈ post := by simpa [rows,or_assoc] using hr
    rcases hr' with h | rfl | h
    · exact (valid r (List.mem_append_left _ h)).1
    · exact pathWell ok
    · exact (valid r (List.mem_append_right _ h)).1
  have simple {t k out} (tagged : pathTag t = true) (read : pathRoleStrings pool (rows pre post t k) = .ok out) :
      out = ((pre.filterMap (ref pool)) ++ [(t,(StringTable.mk pool).lookup k)] ++ post.filterMap (ref pool)).toArray := by
    rw [refs (inside t k tagged)] at read
    simpa [rows,ref,isString tagged] using (Except.ok.inj read).symm
  rw [simple old first,simple path next,bits]
  have preClear := part (pool := pool) (xs := pre) (fun r h => (valid r (List.mem_append_left _ h)).2)
  have postClear := part (pool := pool) (xs := post) (fun r h => (valid r (List.mem_append_right _ h)).2)
  have empty (xs : List (Nat × Option ByteArray)) (ok : ∀ r ∈ xs, pathTag r.1 = false) :
      xs.filter (fun r => pathTag r.1) = [] := List.filter_eq_nil_iff.mpr (fun r hr => by simp [ok r hr])
  apply And.intro
  · simp [old,path]
  · apply Array.toList_inj.mp
    simp [paths,path,empty _ preClear,empty _ postClear]
end VersionSupport.PlanName
#print axioms VersionSupport.PlanName.atIndex
namespace VersionSupport.PlanName
private theorem prepared {xs : List PathIndex}
    (read : PathIndex.prepare sites text allow #[] xs = .ok (some picked)) :
    ∀ site i, (site,i) ∈ picked → site ∈ xs ∧ PathIndex.choose sites text site = some i := by
  induction xs generalizing picked with
  | nil => simp [PathIndex.prepare,pure,Except.pure] at read; subst picked; simp
  | cons x xs ih =>
    cases choice : PathIndex.choose sites text x with
    | none => simp [PathIndex.prepare,choice,pure,Except.pure] at read
    | some k =>
      cases tail : PathIndex.prepare sites text allow #[] xs with
      | error => simp [PathIndex.prepare,choice,tail,need,bind,Except.bind,pure,Except.pure] at read; grind
      | ok result =>
        cases result with
        | none => simp [PathIndex.prepare,choice,tail,need,bind,Except.bind,pure,Except.pure] at read; grind
        | some rest =>
          have selected : picked = (x,k)::rest := by
            simp [PathIndex.prepare,choice,tail,need,bind,Except.bind,pure,Except.pure] at read
            grind
          subst picked
          intro site i hi
          rcases List.mem_cons.mp hi with same|later
          · obtain ⟨rfl,rfl⟩ := Prod.mk.inj same; exact ⟨by simp,choice⟩
          · obtain ⟨mem,yes⟩ := ih tail site i later; exact ⟨List.mem_cons_of_mem _ mem,yes⟩

theorem plannedName (plan : planPathIndices f src text sites allowed fixed frame = .ok (some (picked,ws)))
    (member : (site,i) ∈ picked) (ordinary : site.counted = none) : site.pool.lookup i = some text := by
  cases read : PathIndex.prepare sites text allowed #[] sites.toList with
  | error => simp [planPathIndices,read,bind,Except.bind] at plan
  | ok value =>
    cases value with
    | none => simp [planPathIndices,read,bind,Except.bind,pure,Except.pure] at plan
    | some result =>
      have same : result = picked := by
        simp [planPathIndices,read,need,bind,Except.bind,pure,Except.pure] at plan
        grind
      subst result
      have ⟨present,selected⟩ := prepared read site i member
      exact chosen selected (Array.mem_toList_iff.mp present) ordinary
end VersionSupport.PlanName
#print axioms VersionSupport.PlanName.plannedName
