import NameCells
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded Patchelf.Elf.NeededReplacement
namespace Patchelf.Research.ForceRole

/-- A selected part of a single licensed assignment supplies the complete requested spelling. -/
theorem assignedSpelling (valid : Licensed src ws []) (member : (area,patch)∈ws)
    (start : area.pos+j=pool.pos+i) (ends : i+b.size+1≤pool.len)
    (clean : (StringTable.findNullFrom b 0 0).getD b=b)
    (selected : patch.extract j (j+b.size+1)=b.push 0) : Spelling src ws pool i b := by
  refine ⟨ends,clean,?_⟩
  intro k
  obtain ⟨_,_,bytes⟩ := valid.1 (area,patch) member
  have bound := congrArg ByteArray.size selected
  simp only [ByteArray.size_extract,ByteArray.size_push] at bound
  have kBound := k.isLt
  simp only [ByteArray.size_push] at kBound
  have jBound : j+k.val<patch.size := by omega
  have value := bytes ⟨j+k.val,jBound⟩
  dsimp only at value
  rw [show pool.pos+(i+k.val)=area.pos+(j+k.val) by omega,value,Option.getD_some]
  have atK := congrArg (fun bytes : ByteArray => bytes[k.val]?) selected
  have r : k.val < j+b.size+1-j := by omega
  simpa [DormantFrame.extract_at _ _ _ _ r,getElem?_pos patch (j+k.val) jBound,getElem?_pos (b.push 0) k.val k.isLt] using atK

/-- Only the selected original bytes and their first terminator need a frame. -/
theorem retainedSpelling (frame : Licensed src ws [⟨pool.pos+i,b.size+1⟩]) (ends : i+b.size+1≤pool.len)
    (clean : (StringTable.findNullFrom b 0 0).getD b=b)
    (stored : (Span.mk (pool.pos+i) (b.size+1)).bytes src=b.push 0) : Spelling src ws pool i b := by
  let area : Span := ⟨pool.pos+i,b.size+1⟩
  have inside := (frame.2 area (by simp [area])).1
  have valid : Licensed src ws [] := ⟨frame.1,by simp⟩
  have bound : poolCells src ws area=b.push 0 :=
    (poolCells_emitted valid inside).symm.trans ((emit_read frame (s:=area) (by simp [area])).trans stored)
  refine ⟨ends,clean,?_⟩
  intro k
  have idx : k.val<area.len := by simpa [area] using k.isLt
  have len : (poolCells src ws area).size=area.len := Array.size_ofFn
  have read := congrArg (fun bytes : ByteArray => bytes[k.val]?) bound
  change (poolCells src ws area)[k.val]?=(b.push 0)[k.val]? at read
  rw [getElem?_pos (poolCells src ws area) k.val (by omega),getElem?_pos (b.push 0) k.val k.isLt,Option.some.injEq] at read
  simpa [poolCells,area,Nat.add_assoc,ByteArray.getElem_eq_getElem_data,Array.getElem_ofFn] using read
end Patchelf.Research.ForceRole
