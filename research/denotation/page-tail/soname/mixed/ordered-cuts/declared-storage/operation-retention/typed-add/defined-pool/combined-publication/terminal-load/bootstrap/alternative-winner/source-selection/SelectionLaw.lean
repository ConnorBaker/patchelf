import EntryObservation
import FinalClosure
open Patchelf Elf CLI
namespace EntryObservation

def observedBit (i v : Nat) := (v >>> i) &&& 1

/-- Enrolling the program's exit bit allows distinct material bytes. Its
    compatibility judgment follows from the same reader used by runFlags. -/
theorem enrolled {src out : ByteArray} {old new : Nat}
    (before : sample src = .ok (i,x,old)) (after : sample out = .ok (j,y,new)) :
    (FileConsumer.retain "entry exit" exitBit).check src out = .ok () ↔
      observedBit i old = observedBit j new := by
  rw [EnrolledBootstrap.retain]
  simp [exitBit,before,after,observedBit,bind,Except.bind,pure,Except.pure,eq_comm]

/-- The only place with permission to write accepts a proof for its exact
    file, context and output. Every success returned by the normal mover carries it. -/
theorem selectedReaders {o : Options} {src : ByteArray} (pair : AcceptedFile o src) :
    ∀ c ∈ o.consumers, c.check src pair.val.1 = .ok () :=
  (EnrolledBootstrap.all o.consumers).mp pair.property

theorem inputPredictions :
    (List.range 8).map (fun i =>
      (observedBit i 114 == observedBit i 88,observedBit i 114 == observedBit i 0)) =
    [(true,true),(false,false),(true,true),(false,true),(true,false),(false,false),(true,false),(true,true)] := by decide

end EntryObservation
#print axioms EntryObservation.enrolled
#print axioms EntryObservation.selectedReaders
#print axioms EntryObservation.inputPredictions
