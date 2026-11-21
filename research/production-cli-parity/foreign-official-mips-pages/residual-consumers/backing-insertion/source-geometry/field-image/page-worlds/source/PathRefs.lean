import WorldRole
set_option linter.unusedSimpArgs false
open Patchelf Elf ClassView Fields
namespace Fields.Columns
private theorem countedName (old raw : ByteArray) :
    (StringTable.mk (old++raw.push 0)).lookup old.size=some ((StringTable.findNullFrom raw 0 0).getD raw) :=
  StringTable.lookup_of_stored_bytes _ _ _
    (ByteArray.extract_append_eq_right rfl (by simp [ByteArray.size_push,Nat.add_assoc]))
def pathRow (count mode addr size : Nat) (r : Row) : Row :=
  if pathTag r.1 then (mode,count) else (r.1,if r.1=5 then addr else if r.1=10 then size else r.2)
def pathRef (mode : Nat) (text : ByteArray) (r : Ref) : Ref := if pathTag r.1 then (mode,text) else r
private theorem filter_transport (xs : List α) (f : α → Except String (Option β))
    (g : γ → Except String (Option δ)) (put : α → γ) (act : β → δ)
    (step : ∀ x∈xs, ∀ n, f x=.ok n → g (put x)=.ok (n.map act))
    (seen : xs.filterMapM f=.ok ys) : (xs.map put).filterMapM g=.ok (ys.map act) := by
  induction xs generalizing ys with
  | nil => cases seen; rfl
  | cons hd tl ih =>
    rw [List.filterMapM_cons] at seen
    rw [List.map_cons,List.filterMapM_cons]
    cases h : f hd with
    | error e => rw [h] at seen; cases seen
    | ok n =>
      rw [step hd (by simp) n h]
      cases t : tl.filterMapM f with
      | error e => rw [h] at seen; cases n <;> simp [bind,Except.bind,t] at seen
      | ok ts =>
        rw [h] at seen
        cases n <;> simp only [bind,Except.bind,pure,Except.pure,t] at seen <;>
          cases seen <;> simp [bind,Except.bind,pure,Except.pure,ih (fun x hx => step x (by simp [hx])) t]

/-- The actual ordered string interpreter respects retagged/retargeted path
rows and untouched nonpath indices in the copied original pool. -/
theorem path_refs_to (old copied text : ByteArray) (rows : Array Row) (mode addr size : Nat)
    (tag : mode=15 ∨ mode=29)
    (before : refStrings old rows=.ok refs)
    (kept : ∀ r∈rows, ∀ name, pathTag r.1=false → stringRefTag r.1=true →
      (StringTable.mk old).lookup r.2=some name → (StringTable.mk copied).lookup r.2=some name) :
    refStrings (copied++text.push 0) (rows.map (pathRow copied.size mode addr size))=
      .ok (refs.map (pathRef mode ((StringTable.findNullFrom text 0 0).getD text))) := by
  let f := fun (r : Row) => if stringRefTag r.1 then some <$> readRef old r else pure none
  let g := fun (r : Row) => if stringRefTag r.1 then some <$> readRef (copied++text.push 0) r else pure none
  have step (r : Row) (member : r∈rows) (n : Option Ref) (h : f r=.ok n) :
      g (pathRow copied.size mode addr size r)=.ok (n.map (pathRef mode ((StringTable.findNullFrom text 0 0).getD text))) := by
    rcases r with ⟨k,ix⟩
    have modeString : stringRefTag mode=true := by rcases tag with rfl|rfl <;> rfl
    by_cases path : pathTag k=true
    · have oldString : stringRefTag k=true := by
        simp only [pathTag,Bool.or_eq_true,beq_iff_eq] at path
        rcases path with rfl|rfl <;> rfl
      cases lookup : (StringTable.mk old).lookup ix with
      | none => simp [f,oldString,readRef,lookup,bind,Except.bind,Functor.map,Except.map,pure,Except.pure] at h
      | some name =>
        have which : n=some (k,name) := by simpa [f,oldString,readRef,lookup,bind,Except.bind,pure,Except.pure,Functor.map,Except.map] using h.symm
        rw [which]
        simp only [g,pathRow,path,if_true,modeString,readRef,countedName copied text,
          pathRef,Option.map_some,bind,Except.bind,pure,Except.pure,Functor.map,Except.map]
    · have noPath : pathTag k=false := Bool.eq_false_iff.mpr path
      by_cases five : k=5
      · subst k
        have which : n=none := by simpa [f,stringRefTag,pure,Except.pure] using h.symm
        rw [which]
        simp [g,pathRow,stringRefTag,pathTag,pure,Except.pure]
      by_cases ten : k=10
      · subst k
        have which : n=none := by simpa [f,stringRefTag,pure,Except.pure] using h.symm
        rw [which]
        simp [g,pathRow,stringRefTag,pathTag,pure,Except.pure]
      by_cases string : stringRefTag k=true
      · cases lookup : (StringTable.mk old).lookup ix with
        | none => simp [f,string,readRef,lookup,bind,Except.bind,Functor.map,Except.map,pure,Except.pure] at h
        | some name =>
          have which : n=some (k,name) := by simpa [f,string,readRef,lookup,bind,Except.bind,pure,Except.pure,Functor.map,Except.map] using h.symm
          rw [which]
          have copiedRead := kept (k,ix) member name noPath string lookup
          have kept := retained_pool_read copied (text.push 0) ix name copiedRead
          simp [g,pathRow,noPath,five,ten,string,readRef,kept,pathRef,bind,Except.bind,pure,Except.pure,Functor.map,Except.map]
      · have which : n=none := by simpa [f,string,pure,Except.pure] using h.symm
        rw [which]
        simp [g,pathRow,noPath,five,ten,string,pure,Except.pure]
  cases rows with | mk xs =>
    simp only [refStrings,List.map_toArray,List.filterMapM_toArray] at before ⊢
    change List.toArray <$> xs.filterMapM f = _ at before
    change List.toArray <$> (xs.map (pathRow copied.size mode addr size)).filterMapM g = _
    generalize e : xs.filterMapM f=result at before
    cases result with
    | error e => cases before
    | ok rs =>
      change Except.ok rs.toArray = _ at before
      cases before
      rw [filter_transport xs f g _ _ (fun x hx => step x (by simpa using hx)) e]
      simp [Functor.map,Except.map]
theorem path_refs (old text : ByteArray) (rows : Array Row) (mode addr size : Nat)
    (tag : mode=15 ∨ mode=29) (before : refStrings old rows=.ok refs) :
    refStrings (old++text.push 0) (rows.map (pathRow old.size mode addr size))=
      .ok (refs.map (pathRef mode ((StringTable.findNullFrom text 0 0).getD text))) :=
  path_refs_to old old text rows mode addr size tag before (fun _ _ _ _ _ h => h)
end Fields.Columns
#print axioms Fields.Columns.path_refs
