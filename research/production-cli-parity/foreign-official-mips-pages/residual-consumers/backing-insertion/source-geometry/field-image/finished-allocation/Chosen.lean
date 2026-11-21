import SelectedFinish
import Capacity
open Patchelf Elf ClassView Fields
namespace Patchelf.Research.Growth
def extractWords (ws : List PlacementWrite) := ws.filterMap fun
  | .word s b k x => some (Assignment.mk s b k x)
  | .copy .. => none
private theorem fromWords (xs : List Assignment) : extractWords (xs.map Assignment.write)=xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simpa only [List.map_cons,extractWords,List.filterMap_cons,Assignment.write] using congrArg (x :: ·) ih

structure Chosen (o : Origins) (b text : ByteArray) (refs : Array (Nat × ByteArray)) (page : Nat) where
  plan : PlacementImage
  finish : ByteArray → Except String ByteArray
  chosen : prepareInsertion b text 15 false none page false true none false false true=.ok (.placed plan finish)
  staged : plan.staged=b
  format : plan.format=o.f
  profile : Profile plan (o.move b text) (extractWords plan.operations.writes.toList)
  concludes : Finishes o b text refs finish

/-- The source-domain proof makes the actual source selector total. Selection
contains the field assignments and no reconstructed target or readback. -/
def choose (o : Origins) (b text : ByteArray) (refs : Array (Nat × ByteArray)) (page : Nat)
    (src : SourceLayout o b text refs page) : Chosen o b text refs page := by
  have admitted := preparedFinish o b text refs page src
  match eq : prepareInsertion b text 15 false none page false true none false false true with
  | .error err => exact False.elim (by obtain ⟨_,_,ok,_⟩ := admitted; rw [eq] at ok; cases ok)
  | .ok (.direct _) => exact False.elim (by obtain ⟨_,_,ok,_⟩ := admitted; rw [eq] at ok; cases ok)
  | .ok (.placed p k) =>
    refine ⟨p,k,eq,?_,?_,?_,?_⟩ <;> obtain ⟨w,f,ok,⟨_,es,words,bounds⟩,done_⟩ := admitted <;> rw [eq] at ok <;> cases ok
    · rfl
    · rfl
    · obtain ⟨cut,fit⟩ := fit_after o b text (max 1 page) src.fileRoom
      simp only [words,fromWords]
      exact ⟨words,rfl,rfl,cut,fit,bounds⟩
    · exact done_
end Patchelf.Research.Growth
#print axioms Patchelf.Research.Growth.choose
