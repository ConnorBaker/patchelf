import ElectionBodies
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
open Patchelf.Elf
namespace Patchelf.Elf.ClassView.WorldComparison
theorem objects_worlds (elect : Election) (s : ByteArray) : nextobjects elect s = priorobjects elect s := by
  simp [nextobjects,priorobjects,values,bind_assoc]
theorem versions_worlds (elect : Election) (s : ByteArray) : nextversions elect s = priorversions elect s := by
  simp [nextversions,priorversions,values,bind_assoc]
theorem roles_worlds (elect : Election) (v : View) (s : ByteArray) (linked : Bool) : nextroles elect v s linked = priorroles elect v s linked := by
  simp [nextroles,priorroles,values,bind_assoc] <;> try rfl
theorem notes_worlds (elect : Election) (s : ByteArray) (use : ProgramTableUse) (visit : Format → Span → List RuntimeNoteArea → Except String α) :
    nextnotes elect s use visit = priornotes elect s use visit := by
  simp [nextnotes,priornotes,values,bind_assoc] <;> try rfl
theorem interp_worlds (elect : Election) (v : View) (s : ByteArray) (read : List LoadPages → Nat → Except String α) :
    nextinterp elect v s read = priorinterp elect v s read := by
  simp [nextinterp,priorinterp,values,bind_assoc]
  congr 1
  funext ws
  congr 1
  funext x
  split <;> simp only [map_eq_pure_bind, bind_assoc, pure_bind] <;> rfl
end Patchelf.Elf.ClassView.WorldComparison

#print axioms Patchelf.Elf.ClassView.WorldComparison.interp_worlds
#print axioms Patchelf.Elf.ClassView.WorldComparison.notes_worlds
#print axioms Patchelf.Elf.ClassView.WorldComparison.roles_worlds
#print axioms Patchelf.Elf.ClassView.WorldComparison.objects_worlds
#print axioms Patchelf.Elf.ClassView.WorldComparison.versions_worlds
