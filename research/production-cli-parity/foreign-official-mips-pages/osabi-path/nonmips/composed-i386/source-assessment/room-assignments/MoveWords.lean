import RoomWords
open Patchelf Elf ClassView StoredNeeded
open Patchelf.Research Growth ClassWrites ProductionInsertion
namespace PoolAppend
abbrev Fields := List (Slot × Nat)
def slots (s : Schema) (base : Nat) (xs : Fields) : List Origin :=
  xs.map (fun p => ⟨s,base,p.1,p.2⟩)
def FitsAll (os : List Origin) (size : Nat) := ∀ o∈os, Fits o.schema o.base size o.slot o.value
instance (os : List Origin) (size : Nat) : Decidable (FitsAll os size) := by unfold FitsAll Fits; infer_instance

def putSlots (f : Format) (s : Schema) (base : Nat) (xs : Fields) (start : ByteArray) : Except String ByteArray :=
  forIn xs start (fun (p : Slot × Nat) buf => do return ForInStep.yield (← f.put buf s base p.1 p.2))

theorem put_slots (f : Format) (s : Schema) (base : Nat) (xs : Fields) (start : ByteArray)
    (fit : FitsAll (slots s base xs) start.size) :
    putSlots f s base xs start=.ok (emit start (schedule f 0 0 (slots s base xs))) := by
  have h := writes f (slots s base xs) start 0 0 (fun o ho _ => by simpa using fit o ho)
  simpa only [slots,List.forIn_map,update,Nat.zero_le,if_true,Nat.add_zero,putSlots] using h

def moveSlots (v : View) (m : Move) := slots v.format.sectionTable (v.shBase m.index)
  [(.offset,m.file.pos),(.address,m.addr),(.fileSize,m.file.len)]
def loadSlots (v : View) (ld n : Nat) := slots v.format.program (v.phBase ld)
  [(.fileSize,n),(.memorySize,n)]
def moveWords (v : View) (m : Move) (ld n : Nat) :=
  schedule v.format 0 0 (loadSlots v ld n) ++ schedule v.format 0 0 (moveSlots v m)

theorem move_prefix (v : View) (src buf : ByteArray) (m : Move) (ld n : Nat)
    (mf : FitsAll (moveSlots v m) buf.size) (lf : FitsAll (loadSlots v ld n) buf.size) :
    (do let mut out ← writeMove v src buf m none
        for k in [Slot.fileSize,.memorySize] do
          out ← v.format.put out v.format.program (v.phBase ld) k n
        pure out) = .ok (emit buf (moveWords v m ld n)) := by
  let stage := emit buf (schedule v.format 0 0 (moveSlots v m))
  have move := put_slots v.format v.format.sectionTable (v.shBase m.index)
    [(.offset,m.file.pos),(.address,m.addr),(.fileSize,m.file.len)] buf mf
  have next := put_slots v.format v.format.program (v.phBase ld) [(.fileSize,n),(.memorySize,n)] stage
    (by simpa only [stage,emit_size] using lf)
  have wrote : writeMove v src buf m none=.ok stage := by
    unfold writeMove
    change (do let out ← putSlots _ _ _ _ buf; pure out)=_
    rw [move];rfl
  rw [wrote]
  simp only [bind_pure_comp, bind_pure]
  change putSlots _ _ _ [(.fileSize,n),(.memorySize,n)] stage=_
  rw [next]
  simp only [stage,moveWords,emit_append,loadSlots]

end PoolAppend
#print axioms PoolAppend.move_prefix
