import RowLaws

namespace Patchelf.Elf.ClassView.RefTrial

def old (pool : ByteArray) (rows : Array (Nat × Nat)) :
    Except String (Array (Nat × ByteArray)) := do
  let table : StringTable := ⟨pool⟩
  let mut refs := #[]
  for (tag,value) in rows do
    if tag == 1 || tag == 14 || tag == 15 || tag == 29 then
      let some str := table.lookup value | throw "invalid dynamic string"
      refs := refs.push (tag,str)
  return refs
theorem old_eq (pool : ByteArray) (rows : Array (Nat × Nat)) :
    old pool rows = refStrings pool rows := by
  rw [ref_traverse,Array.mapM_eq_foldlM_push,Array.foldlM_filter (w := rfl)]
  let next := fun (acc : Array (Nat × ByteArray)) (r : Nat × Nat) =>
    if stringRefTag r.1 then (do return acc.push (← readRef pool r)) else pure acc
  let body := fun r acc => ForInStep.yield <$> next acc r
  have cast : forIn rows #[] body = rows.foldlM next #[] := by simp [body]
  change old pool rows = rows.foldlM next #[]
  rw [← cast]
  simp only [old,bind_pure]
  congr 1
  funext ⟨tag,i⟩ acc
  by_cases h : stringRefTag tag <;> cases e : (StringTable.mk pool).lookup i <;>
    simp_all [body,next,readRef,stringRefTag,Bind.bind,Except.bind,Pure.pure,Except.pure] <;> rfl

end Patchelf.Elf.ClassView.RefTrial
