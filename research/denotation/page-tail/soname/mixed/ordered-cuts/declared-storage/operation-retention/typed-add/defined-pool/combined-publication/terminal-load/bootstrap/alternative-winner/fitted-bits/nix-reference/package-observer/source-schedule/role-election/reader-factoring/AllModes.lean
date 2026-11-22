import TrialCore
open Patchelf Elf ClassView FixedOrigin.GrowingNames
namespace StoredMigration

theorem allModes (use : ProgramTableUse) (b : ByteArray) :
    pathNameSourceFor use b = factoredPathNameSourceFor use b := by
  cases id : identify (b.extract 0 16) with
  | error e => simp only [pathNameSourceFor,factoredPathNameSourceFor,id]
  | ok f =>
    cases guardEq : PathNameRead.excluded f b with
    | true =>
      unfold PathNameRead.excluded at guardEq
      simp only [pathNameSourceFor,factoredPathNameSourceFor,PathNameRead.excluded,id,pure_bind,guardEq,↓reduceIte]
    | false =>
      unfold PathNameRead.excluded at guardEq
      cases hv : view b with
      | error e =>
        simp only [pathNameSourceFor,factoredPathNameSourceFor,PathNameRead.excluded,id,pure_bind,guardEq,
          Bool.false_eq_true,↓reduceIte,hv]
        rfl
      | ok v =>
        have old : pathNameSourceFor use b=core v f b.size (actualFor use v f b) := by
          simp only [pathNameSourceFor,core,actualFor,actual,PathNameRead.elections,id,pure_bind,guardEq,
            Bool.false_eq_true,↓reduceIte,hv]
          rfl
        rw [old,fields]
        simp only [factoredPathNameSourceFor,PathNameRead.excluded,id,pure_bind,guardEq,
          Bool.false_eq_true,↓reduceIte,hv]
        rfl
end StoredMigration
#print axioms StoredMigration.allModes
