import Patchelf.Elf.PathSymbolNames
open Patchelf.Elf.ClassView Patchelf.Elf
namespace OrderedRowsComparison
private def previous (pool : ByteArray) (rows : Array (Nat × Nat)) : Except String PathStrings := do
  let mut refs := #[]
  for (tag,index) in rows do
    if pathStringTag tag then
      let text := (StringTable.mk pool).lookup index
      need (text.isSome || tag == 15 || tag == 29) "invalid retained dynamic string"
      refs := refs.push (tag,text)
  return refs

private def readRow (pool : ByteArray) (r : Nat × Nat) : Except String (Option (Nat × Option ByteArray)) := do
    let ref := pathStringRef pool r
    if let some (tag,none) := ref then
      need (pathTag tag) "invalid retained dynamic string"
    return ref

private def push (acc : PathStrings) (r : Option (Nat × Option ByteArray)) : PathStrings :=
  match r with | some x => acc.push x | none => acc

theorem all_inputs (pool : ByteArray) (rows : Array (Nat × Nat)) :
    previous pool rows = pathRoleStrings pool rows := by
  unfold previous
  simp only [bind_pure]
  change _ = rows.filterMapM (readRow pool)
  calc
    _ = forIn rows (#[] : PathStrings) (fun r acc =>
        (fun o => ForInStep.yield (push acc o)) <$> readRow pool r) := by
      congr 1
      funext ⟨tag,i⟩ acc
      by_cases h : pathStringTag tag
      · cases e : (StringTable.mk pool).lookup i with
        | some x => simp [h,readRow,pathStringRef,e,need,push,bind,pure,Except.bind,Except.pure,Functor.map,Except.map]
        | none =>
          by_cases ht : pathTag tag <;> simp_all [readRow,pathStringRef,pathTag,need,push,bind,pure,Except.bind,Except.pure,Functor.map,Except.map]
      · simp [h,readRow,pathStringRef,push,Functor.map,Except.map,pure,Except.pure,bind,Except.bind]
    _ = _ := by
      rw [Array.forIn_yield_eq_foldlM]
      unfold Array.filterMapM
      apply Array.foldlM_congr rfl _ rfl rfl
      intro acc r
      cases h : readRow pool r with
      | error e => rfl
      | ok o => cases o <;> rfl
end OrderedRowsComparison
#print axioms OrderedRowsComparison.all_inputs
