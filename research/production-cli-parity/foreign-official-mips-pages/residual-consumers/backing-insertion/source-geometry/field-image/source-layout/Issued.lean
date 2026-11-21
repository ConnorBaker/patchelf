import RoomSource
import ImageLaw
open Patchelf Elf ClassView Fields
namespace Patchelf.Research.Growth
def RecordOK (n : Nat) (p : PlacementWrites) :=
  p.size=n ∧ ∃ es : List Assignment, p.writes.toList=es.map Assignment.write ∧
    ∀ e∈es, Fits e.schema e.base n e.slot e.value
theorem empty_ok (n : Nat) : RecordOK n ⟨n,#[]⟩ := ⟨rfl,[],rfl,by simp⟩

theorem record_ok (s : Schema) (base : Nat) (k : Slot) (value : Nat) (p : PlacementWrites)
    (state : RecordOK n p) (fit : Fits s base n k value) :
    ∃ q, p.word s base k value=.ok q ∧ RecordOK n q := by
  obtain ⟨size,es,writes,all⟩ := state
  obtain ⟨width,range,valueFit⟩ := fit
  unfold PlacementWrites.word
  simp only [size,decide_eq_true width,Span.within,decide_eq_true range,decide_eq_true valueFit,Bool.and_self,ite_true]
  refine ⟨_,rfl,rfl,es++[⟨s,base,k,value⟩],?_,?_⟩
  · simp [writes,Assignment.write]
  · intro e member
    rcases List.mem_append.mp member with h|h
    · exact all e h
    · have same := List.mem_singleton.mp h
      exact same ▸ ⟨width,range,valueFit⟩

theorem room_recorded (v : View) (src : ByteArray) (a : Span) (page : Nat)
    (domain : FitsGeometry v src a page (fun _ => False)) :
    ∃ p, roomFields v src ⟨src.size,#[]⟩ a page PlacementWrites.word=.ok (advance v src a page,p) ∧
      RecordOK src.size p :=
  room_source v src a page (fun _ => False) domain _ _ _ (empty_ok _) (fun s b k x p ok fit _ => record_ok s b k x p ok fit)
end Patchelf.Research.Growth
#print axioms Patchelf.Research.Growth.room_recorded
