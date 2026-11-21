import ModeVersionRole
import ModeResidual
open Patchelf Elf ClassView ModeSource
namespace ModeNine
set_option linter.unusedSimpArgs false

def names (request : Option (Nat×ByteArray)) (pool : ByteArray) (rows : Array (Nat×Nat)) := do
  let values ← pathRoleStrings pool rows
  return match request with
    | none => values
    | some (tag,text) => setPathRefs tag (some (some text)) values

private def step (p : ByteArray) (r : Nat×Nat) (a : PathStrings) : Except String (ForInStep PathStrings) := do
  if pathStringTag r.1 then
    let n := (StringTable.mk p).lookup r.2
    need (n.isSome || r.1==15 || r.1==29) "invalid retained dynamic string"
    return .yield (a.push (r.1,n))
  return .yield a

private theorem loop (xs : List (Nat×Nat)) (pool text : ByteArray) (mode : t=15 ∨ t=29)
    (same : ∀ r∈xs, pathTag r.1=true → (StringTable.mk pool).lookup r.2=some text)
    (old : forIn xs a (step pool)=.ok z) :
    forIn (xs.map (tagOnly t)) (setPathRefs t (some (some text)) a) (step pool)=
      .ok (setPathRefs t (some (some text)) z) := by
  let act := setPathRefs t (some (some text)) (α:=Option ByteArray)
  have right {acc y : PathStrings} (r : Nat×Nat) (h : ∀ _ : pathTag r.1=true, (StringTable.mk pool).lookup r.2=some text)
      (seen : step pool r acc=.ok (.yield y)) : step pool (tagOnly t r) (act acc)=.ok (.yield (act y)) := by
    obtain ⟨k,i⟩ := r
    by_cases pp : pathTag k=true
    · have n := h pp
      simp only [pathTag,Bool.or_eq_true,beq_iff_eq] at pp
      rcases pp with rfl|rfl <;> rcases mode with rfl|rfl <;>
        simp [step,tagOnly,pathTag,pathStringTag,n,need,bind,Except.bind,pure,Except.pure] at seen ⊢ <;>
        subst y <;> simp [act,setPathRefs,Array.map_push,pathTag]
    · by_cases positive : pathStringTag k=true
      · have non : k≠15 ∧ k≠29 := by constructor <;> rintro rfl <;> contradiction
        cases n : (StringTable.mk pool).lookup i with
        | none => simp [step,positive,n,non,need,bind,Except.bind] at seen
        | some txt =>
          simp [step,tagOnly,pp,positive,n,need,bind,Except.bind,pure,Except.pure] at seen ⊢
          subst y; simp [act,setPathRefs,Array.map_push,pp]
      · simp [step,tagOnly,pp,positive,bind,Except.bind,pure,Except.pure] at seen ⊢
        exact congrArg act seen
  induction xs generalizing a z with
  | nil => cases old; rfl
  | cons r xs ih =>
    simp only [List.forIn_cons] at old
    simp only [List.map_cons,List.forIn_cons]
    cases h : step pool r a with
    | error e => rw [h] at old; cases old
    | ok y =>
      cases y with
      | done v => simp [step] at h; split at h <;> simp_all [need,bind,Except.bind,pure,Except.pure] <;> (try split at h) <;> cases h
      | yield v =>
        rw [h] at old
        rw [right r (same r (by simp)) h]
        exact ih (fun n hn => same n (by simp [hn])) old

def namesPair (text pool : ByteArray) (rows : Array (Nat×Nat)) (mode : t=15 ∨ t=29) :
    Except String {v // names (some (t,text)) pool rows=.ok v ∧ names none pool (rows.map (tagOnly t))=.ok v} := do
  let ⟨old,hr⟩ ← ModeVersions.readOk (pathRoleStrings pool rows)
  let ⟨same⟩ ← ModeVersions.needProof (∀ r∈rows, pathTag r.1=true → (StringTable.mk pool).lookup r.2=some text)
    "different original path spelling"
  have eq (rs : Array (Nat×Nat)) : pathRoleStrings pool rs = forIn rs.toList #[] (step pool) := by
    simp only [pathRoleStrings,Array.forIn_toList,bind_pure]
    rfl
  have after := loop rows.toList pool text mode (by simpa using same) ((eq rows).symm.trans hr)
  have actual : pathRoleStrings pool (rows.map (tagOnly t))=.ok (setPathRefs t (some (some text)) old) := by
    simpa only [eq,Array.toList_map,setPathRefs,Array.map_empty] using after
  return ⟨setPathRefs t (some (some text)) old,by simp [names,hr,bind,Except.bind,pure,Except.pure],by simp [names,actual,bind,Except.bind,pure,Except.pure]⟩
end ModeNine
