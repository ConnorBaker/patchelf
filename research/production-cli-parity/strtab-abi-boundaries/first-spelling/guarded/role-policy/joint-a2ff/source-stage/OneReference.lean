import DynamicWire
open Patchelf.Elf Patchelf.Elf.ClassView
namespace FirstStage

theorem one_reference (pool path : ByteArray) (pre : List (Nat × Nat)) (tag : Nat)
    (other : ∀ r ∈ pre, stringRefTag r.1 = false) (registered : stringRefTag tag = true)
    (read : (StringTable.mk pool).lookup 1 = some path) :
    refStrings pool (pre ++ [(tag,1)]).toArray = .ok #[(tag,path)] := by
  unfold refStrings
  rw [List.filterMapM_toArray]
  let visit := fun (row : Nat × Nat) =>
    if stringRefTag row.1 then some <$> readRef pool row else pure none
  have kept : (pre ++ [(tag,1)]).filterMapM visit = .ok [(tag,path)] := by
    induction pre with
    | nil => simp [visit,registered,readRef,read,Bind.bind,Except.bind,Functor.map,Except.map,pure,Except.pure]
    | cons r rest ih =>
      have exclude := other r (by simp)
      have skip : visit r = .ok none := by simp [visit,exclude,pure,Except.pure]
      rw [List.cons_append,List.filterMapM_cons,skip]
      exact ih (fun x hx => other x (by simp [hx]))
  change List.toArray <$> (pre ++ [(tag,1)]).filterMapM visit = _
  rw [kept]
  rfl
end FirstStage
#print axioms FirstStage.one_reference
