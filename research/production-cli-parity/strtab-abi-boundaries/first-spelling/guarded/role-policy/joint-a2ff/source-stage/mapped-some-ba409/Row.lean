import Patchelf.Elf.MappedPathSet
open Patchelf.Elf Patchelf.Elf.ClassView
namespace ChangedRole
abbrev Row := Nat × Nat
def scan (pool : ByteArray) (refs : PathStrings) (row : Row) : Except String PathStrings := do
  if !pathStringTag row.1 then return refs
  let text := (StringTable.mk pool).lookup row.2
  need (text.isSome || row.1 == 15 || row.1 == 29) "invalid retained dynamic string"
  return refs.push (row.1,text)
theorem role_eq (p : ByteArray) (rs : Array Row) :
    pathRoleStrings p rs = rs.toList.foldlM (scan p) #[] := by
  have body (row : Row) (refs : PathStrings) :
      (match row with
       | (tag,index) =>
         if pathStringTag tag then do
           let text := (StringTable.mk p).lookup index
           need (text.isSome || tag == 15 || tag == 29) "invalid retained dynamic string"
           pure (ForInStep.yield (refs.push (tag,text)))
         else pure (ForInStep.yield refs)) = ForInStep.yield <$> scan p refs row := by
    rcases row with ⟨tag,index⟩
    cases tagBool : pathStringTag tag <;> simp [scan,tagBool]
  cases rs with | mk xs =>
    simp only [pathRoleStrings,List.forIn_toArray,bind_pure_comp,bind_pure,map_pure]
    have loop (xs : List Row) (init : PathStrings) :
        forIn xs init (fun x r => ForInStep.yield <$> scan p r x) = xs.foldlM (scan p) init := by
      induction xs generalizing init with
      | nil => rfl
      | cons r rs ih =>
        simp only [List.forIn_cons,List.foldlM_cons]
        cases h : scan p init r <;> simp only [Bind.bind,Except.bind,Functor.map,Except.map]; apply ih
    rw [← loop]
    apply congrArg (fun f => forIn xs #[] f)
    funext row refs
    exact body row refs
/-- The prefix may contain any registered tag, retained index or duplicated name. -/
theorem setLast (p : ByteArray) (pre : Array Row) (refs : PathStrings)
    (was : pathRoleStrings p pre = .ok refs)
    (i : Nat) (text : ByteArray) (found : (StringTable.mk p).lookup i = some text) (force : Bool) :
    pathRoleStrings p (pre.push (if force then 15 else 29,i)) =
      .ok (refs.push (if force then 15 else 29,some text)) := by
  rw [role_eq] at was ⊢
  simp only [Array.toList_push,List.foldlM_append,was]
  cases force <;> simp [scan,pathStringTag,found,need,Bind.bind,Except.bind,Pure.pure,Except.pure]
end ChangedRole
#print axioms ChangedRole.setLast
