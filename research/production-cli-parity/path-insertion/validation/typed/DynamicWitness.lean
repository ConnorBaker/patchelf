import TypedWitness
import DynamicInput
import MaterialAdmission

namespace Patchelf.Research.ProductionInsertion
open Elf Elf.ClassView SourceStage

/-- The typed reader and class reader select the same original table. Full
    physical spare validation is supplied by the ordinary allocation gate. -/
theorem SelectedInput.dynamic_of_spare {src : ByteArray} {s : String} {a : Input}
    (i : SelectedInput src s a 29) (m : MaterialAdmission.Packet src s a)
    (spare : a.v.format.checkSpare src a.dyn.file (a.ids src).size = .ok ()) :
    DynamicInput i.toTypedInput false m.old := by
  have source : RowSource i.v src i.p m.old := by
    rw [i.view,i.placement]
    exact m.materials.rowSource
  refine ⟨source,i.stopIndex.symm.trans source.stop,i.dynPos,i.dynLen,?_,?_,i.oldLength,?_⟩
  · rw [← i.poolSize,i.placement]
    exact m.materials.dynCopy
  · rw [← i.stopIndex,i.view,i.placement]
    exact spare
  · rw [i.placement]
    rfl

theorem SelectedInput.dynamic_of_gates {src : ByteArray} {s : String} {a : Input}
    (i : SelectedInput src s a 29) (m : MaterialAdmission.Packet src s a)
    (g : Gates a src s.toUTF8 29 pageSize) : DynamicInput i.toTypedInput false m.old :=
  i.dynamic_of_spare m g.spare

end Patchelf.Research.ProductionInsertion
