import Candidate
import Paired
open Patchelf Elf ClassView FixedOrigin.GrowingNames
namespace StoredMigration

def actualFor (use : ProgramTableUse) (v : View) (f : Format) (b : ByteArray) :=
  { actual v f b with worlds := PathNameRead.elections use v f b }

private theorem okbind (a : α) (g : α → Except String β) : (Except.ok a >>= g) = g a := rfl

theorem fields (use : ProgramTableUse) (v : View) (f : Format) (b : ByteArray) :
    core v f b.size (actualFor use v f b) = PathNameRead.fields use v f b := by
  unfold core actualFor actual PathNameRead.fields PathNameRead.linked PathNameRead.sectionStep PathNameRead.sectionArea
  simp only [pure_bind]
  congr 1
  funext st
  unfold PathNameRead.readWorlds
  split <;> simp only [←StoredDispatch.appendM_nil,StoredDispatch.appendM,PathNameRead.inWorld,bind_assoc,pure_bind]
  congr 1
  funext ww
  congr 1
  congr 1
  funext w acc
  congr 1
  congr 1
  funext x rs
  simp only [PathNameRead.mappedRole,PathNameRead.roleGroups,PathNameRead.groupLoop,PathNameRead.groupRead,
    PathNameRead.bounds,bind_assoc,pure_bind]
  congr 1
  funext dyn
  cases h : (v.dynamicExtents b x.2)[0]? with
  | none => rfl
  | some e =>
    simp only [okbind,bind_assoc,pure_bind]
    congr 1
    funext pool
    split <;> simp only [bind_assoc,pure_bind] <;> try rfl
    congr 1
    funext sym
    congr 1
    funext c
    split <;> simp only [bind_assoc,pure_bind] <;> rfl
end StoredMigration
