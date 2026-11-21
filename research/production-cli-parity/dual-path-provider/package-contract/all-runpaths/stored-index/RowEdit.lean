import SourceAction
set_option linter.unusedSimpArgs false
namespace PackageRpath.Stored
open Patchelf.Elf ClassView RetagPackage Action

def path (r : Nat × α) := r.1==15 || r.1==29
def place (w : α) (later : Bool) (r : Nat × α) : Nat × α :=
  if path r then (15, if later then r.2 else w) else r

def rowsFor (w : α) : List (Nat × α) → List (Nat × α) × Bool
  | [] => ([],false)
  | r::rs => let (ys,b) := rowsFor w rs; (place w b r :: ys, path r || b)

def readRow (p : ByteArray) (r : Nat × Nat) : Except String (Option (Nat × ByteArray)) :=
  if stringRefTag r.1 then some <$> readRef p r else pure none

private theorem one (p w : ByteArray) (k : Nat) (h : (StringTable.mk p).lookup k = some w)
    (b : Bool) (r : Nat × Nat) {a} (ha : readRow p r = .ok a) :
    path r = (a.map path).getD false ∧ readRow p (place k b r) = .ok (a.map (place w b)) := by
  obtain ⟨t,i⟩ := r
  by_cases h₁ : t=15 <;> by_cases h₂ : t=29 <;> subst_vars <;> try contradiction
  all_goals cases hv : (StringTable.mk p).lookup i <;> cases b <;>
    simp_all [readRow,readRef,path,place,stringRefTag,Functor.map,Except.map,Pure.pure,Except.pure]
  all_goals try split at ha
  all_goals try simp_all [Functor.map,Except.map,Pure.pure,Except.pure]
  all_goals subst a <;> simp_all [path,place]

private theorem collect (p w : ByteArray) (k : Nat) (h : (StringTable.mk p).lookup k = some w)
    (xs : List (Nat × Nat)) {ys} (hy : xs.filterMapM (readRow p) = .ok ys) :
    (rowsFor k xs).2 = (rowsFor w ys).2 ∧
    (rowsFor k xs).1.filterMapM (readRow p) = .ok (rowsFor w ys).1 := by
  induction xs generalizing ys with
  | nil => cases hy; exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    rw [List.filterMapM_cons] at hy
    cases hx : readRow p x with
    | error e => simp [hx,Bind.bind,Except.bind] at hy
    | ok v =>
      cases ht : xs.filterMapM (readRow p) with
      | error e => cases v <;> simp [hx,ht,Bind.bind,Except.bind,Functor.map,Except.map] at hy
      | ok tail =>
        obtain ⟨flag,rec⟩ := ih ht
        obtain ⟨same,head⟩ := one p w k h (rowsFor w tail).2 x hx
        cases v <;> simp [hx,ht,Bind.bind,Except.bind,Functor.map,Except.map,Pure.pure,Except.pure] at hy
        all_goals subst ys; simp [rowsFor,List.filterMapM_cons,flag,head,same,rec,Bind.bind,Except.bind,Functor.map,Except.map,Pure.pure,Except.pure]

theorem readRows (p w : ByteArray) (k : Nat) (h : (StringTable.mk p).lookup k = some w)
    (xs : List (Nat × Nat)) {old} (hy : refStrings p xs.toArray = .ok old) :
    (rowsFor k xs).2 = (rowsFor w old.toList).2 ∧
    refStrings p (rowsFor k xs).1.toArray = .ok (rowsFor w old.toList).1.toArray := by
  simp only [refStrings,readRefs,List.filterMapM_toArray] at hy ⊢
  change List.toArray <$> xs.filterMapM (readRow p) = .ok old at hy
  cases ht : xs.filterMapM (readRow p) with
  | error _ => simp [ht,Functor.map,Except.map] at hy
  | ok ys =>
    simp [ht,Functor.map,Except.map] at hy
    subst old
    obtain ⟨f,a⟩ := collect p w k h xs ht
    refine ⟨f,?_⟩
    change List.toArray <$> (rowsFor k xs).1.filterMapM (readRow p) = _
    rw [a]; rfl

theorem coords (xs : List (Nat × Nat)) (v tag : Nat) (a : tag ≠ 15) (b : tag ≠ 29) :
    StoredRunpath.uniqueValue (rowsFor v xs).1 tag = StoredRunpath.uniqueValue xs tag := by
  unfold StoredRunpath.uniqueValue
  congr 1
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨t,i⟩ := x
    by_cases h : t=15 <;> by_cases j : t=29 <;> subst_vars <;>
      simp_all [rowsFor,place,path,List.filter_cons,beq_iff_eq,Ne.symm]

theorem final_cons (x : Nat × α) (xs : List (Nat × α)) :
    finalText (x::xs) = (finalText xs).orElse (fun _ => if path x then some x.2 else none) := by
  simp only [finalText,List.reverse_cons,List.find?_append]
  cases h : xs.reverse.find? (fun r => r.1==15 || r.1==29) <;> simp [path,List.find?_cons]
  by_cases a : x.1=15 <;> by_cases b : x.1=29 <;> simp_all
  have hn : (x.1==15 || x.1==29) = false := by simp_all
  rw [hn]

theorem selected (w : α) (xs : List (Nat × α)) :
    (rowsFor w xs).2 = (finalText xs).isSome ∧
    (rowsFor w xs).1.map promote = (rowsFor w xs).1 ∧
    finalText (rowsFor w xs).1 = if (rowsFor w xs).2 then some w else none := by
  induction xs with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨t,v⟩ := x
    obtain ⟨flag,allp,final⟩ := ih
    cases hx : finalText xs <;> by_cases h : t=15 <;> by_cases j : t=29 <;> subst_vars <;>
      simp_all [rowsFor,place,path,final_cons,promote]

theorem active (w : α) (xs : List (Nat × α)) (h : (rowsFor w xs).2 = true) :
    SelectedPath.active (rowsFor w xs).1.toArray = some (15,w) := by
  obtain ⟨_,a,b⟩ := selected w xs
  simpa [a,b,h] using allActive (rowsFor w xs).1

end PackageRpath.Stored
