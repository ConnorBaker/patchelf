import Patchelf.Elf.ClassView

namespace Patchelf.Elf.ClassView

theorem frozen_push (seen : refStrings pool rows = .ok previous)
    (selected : tag == 1 || tag == 14 || tag == 15 || tag == 29)
    (name : (StringTable.mk pool).lookup index = some text) :
    refStrings pool (rows.push (tag,index)) = .ok (previous.push (tag,text)) := by
  unfold refStrings Array.filterMapM at *
  rw [Array.foldlM_push, seen]
  simp [stringRefTag,selected,readRef,name,Bind.bind,Except.bind,pure,Except.pure]
  rfl

end Patchelf.Elf.ClassView
