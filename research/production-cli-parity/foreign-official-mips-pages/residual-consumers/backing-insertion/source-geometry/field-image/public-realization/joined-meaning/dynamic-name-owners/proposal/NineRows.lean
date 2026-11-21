import PathRefs
import Patchelf.Elf.PathSymbolNames
open Patchelf Elf ClassView Fields
namespace Fields.Columns
private def step (pool : ByteArray) (r : Row) (a : PathStrings) : Except String (ForInStep PathStrings) := do
  if pathStringTag r.1 then
    let n := (StringTable.mk pool).lookup r.2
    need (n.isSome || r.1==15 || r.1==29) "invalid retained dynamic string"
    return .yield (a.push (r.1,n))
  return .yield a

private theorem read_eq (pool : ByteArray) (rows : Array Row) :
    pathRoleStrings pool rows = forIn rows.toList #[] (step pool) := by
  simp only [pathRoleStrings,Array.forIn_toList,bind_pure]
  rfl

def requestName (mode : Nat) (text : ByteArray) (r : Nat × Option ByteArray) :=
  if pathTag r.1 then (mode,some text) else r

private theorem loop (xs : List Row) (f : Row → Row) (a b : ByteArray)
    (act : Nat × Option ByteArray → Nat × Option ByteArray)
    (rights : ∀ r ∈ xs, ∀ acc z, step a r acc=.ok (.yield z) →
      step b (f r) (acc.map act)=.ok (.yield (z.map act)))
    (h : forIn xs init (step a)=.ok result) :
    forIn (xs.map f) (init.map act) (step b)=.ok (result.map act) := by
  induction xs generalizing init result with
  | nil => cases h; rfl
  | cons r xs ih =>
    simp only [List.forIn_cons] at h
    simp only [List.map_cons,List.forIn_cons]
    cases eq : step a r init with
    | error e => rw [eq] at h; cases h
    | ok y =>
      cases y with
      | done z =>
        simp [step] at eq
        split at eq <;> simp_all [need,bind,Except.bind,pure,Except.pure] <;> (try split at eq) <;> cases eq
      | yield z =>
        rw [eq] at h
        rw [rights r (by simp) _ _ eq]
        exact ih (fun x hx => rights x (by simp [hx])) h

theorem nineRows (old copied raw : ByteArray) (rows : Array Row) (mode addr size : Nat)
    (tag : mode=15 ∨ mode=29) (before : pathRoleStrings old rows=.ok refs)
    (kept : ∀ r∈rows, ∀ n, pathTag r.1=false → pathStringTag r.1=true →
      (StringTable.mk old).lookup r.2=some n → (StringTable.mk copied).lookup r.2=some n) :
    pathRoleStrings (copied++raw.push 0) (rows.map (pathRow copied.size mode addr size))=
      .ok (refs.map (requestName mode ((StringTable.findNullFrom raw 0 0).getD raw))) := by
  rw [read_eq] at before ⊢
  simp only [Array.toList_map]
  apply (by simpa only [List.map_toArray] using (loop rows.toList (pathRow copied.size mode addr size) old (copied++raw.push 0) (requestName mode ((StringTable.findNullFrom raw 0 0).getD raw)) · before))
  intro ⟨k,i⟩ mem acc z seen
  have fresh : (StringTable.mk (copied++raw.push 0)).lookup copied.size=some ((StringTable.findNullFrom raw 0 0).getD raw) :=
    StringTable.lookup_of_stored_bytes _ _ _ (ByteArray.extract_append_eq_right rfl (by simp [ByteArray.size_push,Nat.add_assoc]))
  by_cases p : pathTag k=true
  · simp only [pathTag,Bool.or_eq_true,beq_iff_eq] at p
    rcases p with rfl|rfl <;> rcases tag with rfl|rfl <;>
      simp [step,pathStringTag,pathRow,pathTag,fresh,need,bind,Except.bind,pure,Except.pure] at seen ⊢ <;>
      subst z <;> simp [Array.map_push,requestName,pathTag]
  · have no := Bool.eq_false_iff.mpr p
    by_cases st : pathStringTag k=true
    · have kt : k≠5 ∧ k≠10 := by constructor <;> rintro rfl <;> contradiction
      have notPath : k≠15 ∧ k≠29 := by constructor <;> rintro rfl <;> contradiction
      cases oldName : (StringTable.mk old).lookup i with
      | none => simp [step,st,oldName,notPath.1,notPath.2,need,bind,Except.bind] at seen
      | some n =>
        have saved := retained_pool_read copied (raw.push 0) i n (kept (k,i) (by simpa using mem) n no st oldName)
        simp [step,st,oldName,need,bind,Except.bind,pure,Except.pure] at seen
        subst z
        simp [step,st,no,pathRow,kt.1,kt.2,saved,need,bind,Except.bind,pure,Except.pure,Array.map_push,requestName]
    · simp [step,st,bind,Except.bind,pure,Except.pure] at seen
      subst z
      simp [step,pathRow,no,st,bind,Except.bind,pure,Except.pure]
private def lifted (r : Ref) : Nat × Option ByteArray := (r.1,some r.2)
private def oldCell (pool : ByteArray) (r : Row) : Except String (Option Ref) :=
  if stringRefTag r.1 then some <$> readRef pool r else pure none

private theorem liftLoop (xs : List Row) (pool : ByteArray) (acc : PathStrings)
    (scope : ∀ r∈xs, pathStringTag r.1=stringRefTag r.1)
    (seen : xs.filterMapM (oldCell pool)=.ok rs) :
    forIn xs acc (step pool)=.ok (acc++(rs.map lifted).toArray) := by
  induction xs generalizing rs acc with
  | nil => cases seen; simp [pure,Except.pure]
  | cons r xs ih =>
    rw [List.filterMapM_cons] at seen
    rw [List.forIn_cons]
    have root := scope r (by simp)
    have more := fun t (ht : t∈xs) => scope t (by simp [ht])
    cases h : xs.filterMapM (oldCell pool) with
    | error e =>
      cases c : oldCell pool r with
      | error a => rw [c] at seen; cases seen
      | ok x => cases x <;> simp [c,h,bind,Except.bind] at seen
    | ok rest =>
      by_cases s : stringRefTag r.1=true
      · cases n : (StringTable.mk pool).lookup r.2 with
        | none => simp [oldCell,s,readRef,n,Functor.map,Except.map,bind,Except.bind] at seen
        | some text =>
          simp [oldCell,s,readRef,n,h,bind,Except.bind,Functor.map,Except.map,pure,Except.pure] at seen
          subst rs
          simp [step,root,s,n,need,bind,Except.bind,pure,Except.pure,ih _ more h,lifted]
      · simp [oldCell,s,h,bind,Except.bind,pure,Except.pure] at seen
        subst rs
        simp [step,root,s,bind,Except.bind,pure,Except.pure,ih _ more h]

/-- Every successful previous four-tag reading determines the ordered nine-tag
    reading when the two predicates agree on this table's actual active rows. -/
theorem fourNine (pool : ByteArray) (rows : Array Row)
    (scope : ∀ r∈rows, pathStringTag r.1=stringRefTag r.1)
    (read : refStrings pool rows=.ok refs) :
    pathRoleStrings pool rows=.ok (refs.map fun r => (r.1,some r.2)) := by
  rw [read_eq]
  cases rows with | mk xs =>
    simp only [refStrings,List.filterMapM_toArray] at read
    change List.toArray <$> xs.filterMapM (oldCell pool)=_ at read
    cases h : xs.filterMapM (oldCell pool) with
    | error e => rw [h] at read; cases read
    | ok rs =>
      rw [h] at read
      cases read
      simpa [lifted] using liftLoop xs pool #[] (fun r hr => scope r (by simpa using hr)) h
end Fields.Columns
#print axioms Fields.Columns.fourNine
#print axioms Fields.Columns.nineRows
