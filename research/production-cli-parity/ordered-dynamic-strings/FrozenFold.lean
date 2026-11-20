import Patchelf.Elf.ClassView

namespace Patchelf.Elf.ClassView

def refStringStep (pool : ByteArray) (refs : Array (Nat × ByteArray)) (row : Nat × Nat) :
    Except String (Array (Nat × ByteArray)) := do
  unless row.1 == 1 || row.1 == 14 || row.1 == 15 || row.1 == 29 do return refs
  let some str := (StringTable.mk pool).lookup row.2 | throw "invalid dynamic string"
  return refs.push (row.1,str)

theorem original_fold (pool : ByteArray) (rows : Array (Nat × Nat)) :
    refStrings pool rows = rows.foldlM (refStringStep pool) #[] := by
  let body := fun r acc => ForInStep.yield <$> refStringStep pool acc r
  have norm : forIn rows #[] body = rows.foldlM (refStringStep pool) #[] := by
    simp [body]
  rw [← norm]
  simp only [refStrings,bind_pure]
  congr 1
  funext ⟨tag,i⟩ acc
  by_cases h : tag == 1 || tag == 14 || tag == 15 || tag == 29 <;>
    cases e : (StringTable.mk pool).lookup i <;> simp_all [body,refStringStep,Bind.bind,Except.bind,pure,Except.pure] <;> rfl

theorem frozen_push (seen : refStrings pool rows = .ok previous)
    (selected : tag == 1 || tag == 14 || tag == 15 || tag == 29)
    (name : (StringTable.mk pool).lookup index = some text) :
    refStrings pool (rows.push (tag,index)) = .ok (previous.push (tag,text)) := by
  rw [original_fold] at *
  rw [Array.foldlM_push,seen]
  simp [refStringStep,selected,name,Bind.bind,Except.bind,pure,Except.pure]

end Patchelf.Elf.ClassView
