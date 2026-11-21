import SelectedEq
import Finished
open Patchelf Elf ClassView Fields
open Patchelf.Research.Growth
namespace Patchelf.Research.FieldFusion
theorem finished_selected_reference (o : Origins) (b text : ByteArray) (refs : Array (Nat × ByteArray)) (page : Nat)
    (h : SourceLayout o b text refs page) (c : Chosen o b text refs page)
    (r : FinishRights o b text refs c.plan (extractWords c.plan.operations.writes.toList)) :
    ∃ out, c.plan.emit=.ok out ∧
      SelectedReference.insertDynamicString b text 15 false none page false true none false false true=.ok out ∧
      (o.move b text).file.bytes out=o.pool.file.bytes b++text.push 0 ∧
      (do (← view out).dynamicStrings out)=.ok (changed refs (visibleText text)) ∧
      (do runtimeStrings (← view out) out)=.ok (changed refs (visibleText text)) := by
  obtain ⟨out,em,run,pool,named,mapped⟩ := finishedChoice o b text refs page h c r
  exact ⟨out,em,(selected_eq o b text refs page h).trans run,pool,named,mapped⟩
end Patchelf.Research.FieldFusion
#print axioms Patchelf.Research.FieldFusion.finished_selected_reference
