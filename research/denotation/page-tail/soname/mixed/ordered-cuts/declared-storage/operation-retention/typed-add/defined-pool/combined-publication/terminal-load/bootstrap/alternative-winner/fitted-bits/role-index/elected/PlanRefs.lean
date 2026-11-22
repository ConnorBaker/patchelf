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

end VersionSupport.PlanName
