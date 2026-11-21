import OwnerSource
open Patchelf Elf ClassView Fields
namespace Patchelf.Research.Growth
def MoveRights (v : View) (src : ByteArray) (m : Move) (load newSize : Nat) :=
  (∀ c∈[(Slot.offset,m.file.pos),(.address,m.addr),(.fileSize,m.file.len)],
    Fits v.format.sectionTable (v.shBase m.index) src.size c.1 c.2) ∧
  ∀ k ∈ [Slot.fileSize,.memorySize], Fits v.format.program (v.phBase load) src.size k newSize
theorem moved (v : View) (src : ByteArray) (m : Move) (load newSize : Nat)
    (rights : MoveRights v src m load newSize) (p : PlacementWrites) (ok : RecordOK src.size p) :
    Ok (movedFields v src p #[m] m.index none load newSize PlacementWrites.word) (RecordOK src.size) := by
  unfold movedFields
  apply bindOk (p := RecordOK src.size)
  · rw [←Array.forIn_toList]
    apply listOk _ _ _ _ p ok
    intro t mem w hw
    have same : t=m := by simpa using mem
    subst t
    simp only [bne_self_eq_false,Bool.false_eq_true,if_false]
    let assign := fun (c : Slot × Nat) (acc : PlacementWrites) => do
      return ForInStep.yield (← acc.word v.format.sectionTable (v.shBase m.index) c.1 c.2)
    have entries : Ok (forIn [(Slot.offset,m.file.pos),(.address,m.addr),(.fileSize,m.file.len)] w assign) (RecordOK src.size) := by
      apply listOk _ _ _ _ w hw
      intro c member b good
      obtain ⟨q,written,bound⟩ := record_ok _ _ _ _ _ good (rights.1 c member)
      exact ⟨q,by simp only [assign,written]; rfl,bound⟩
    obtain ⟨q,issued,hq⟩ := entries
    exact ⟨q,by change (forIn _ w assign >>= fun x => pure (ForInStep.yield x))=_; rw [issued]; rfl,hq⟩
  intro w ok
  apply bindOk (p := RecordOK src.size)
  · apply listOk _ _ _ _ w ok
    intro k member b hb
    obtain ⟨q,written,bound⟩ := record_ok _ _ _ _ _ hb (rights.2 k member)
    exact ⟨q,by simp only [pure_bind,written]; rfl,bound⟩
  intro b hb; exact ⟨b,rfl,hb⟩

def RowRights (f : Format) (size tab sz path addr bytes tag index : Nat) :=
  Fits f.dynamic tab size .value addr ∧ Fits f.dynamic sz size .value bytes ∧
  Fits f.dynamic path size .tag tag ∧ Fits f.dynamic path size .value index
theorem dynamic (v : View) (src : ByteArray) (m : Move) (p : PlacementWrites)
    (ok : RecordOK src.size p) (owners : SourceOwners v src m)
    (r : RowRights v.format src.size tab sz path addr bytes tag index) :
    Ok (dynamicFields v src p #[m] tab sz path addr bytes tag index PlacementWrites.word) (RecordOK src.size) := by
  unfold dynamicFields
  obtain ⟨a,ha,qa⟩ := record_ok _ _ _ _ _ ok r.1
  obtain ⟨b,hb,qb⟩ := record_ok _ _ _ _ _ qa r.2.1
  obtain ⟨c,hc,qc⟩ := record_ok _ _ _ _ _ qb r.2.2.1
  obtain ⟨d,hd,qd⟩ := record_ok _ _ _ _ _ qc r.2.2.2
  simp only [ha,hb,hc,hd,bind,Except.bind,pure,Except.pure]
  obtain ⟨z,done_,good⟩ := symbolFields v src m d qd owners
  exact ⟨z,by rw [done_],good⟩
end Patchelf.Research.Growth
