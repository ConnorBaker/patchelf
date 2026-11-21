import FinishMeaning
open Patchelf Elf ClassView Fields
namespace Patchelf.Research.Growth
theorem tailBytes (old raw : ByteArray) :
    (old++raw.push 0).extract old.size (old.size+raw.size+1)=raw.push 0 :=
  ByteArray.extract_append_eq_right rfl (by simp [ByteArray.size_push,Nat.add_assoc])

theorem countedName (old raw : ByteArray) :
    (StringTable.mk (old++raw.push 0)).lookup old.size=some (visibleText raw) :=
  StringTable.lookup_of_stored_bytes _ _ _ (tailBytes old raw)

theorem request_at (q : Span) (out old raw : ByteArray)
    (len : q.len=(old++raw.push 0).size) (data : q.bytes out=old++raw.push 0) :
    requestedCString out (q.pos+old.size) raw=.ok (visibleText raw) := by
  have whole := congrArg (fun bs : ByteArray => bs.extract old.size (old.size+raw.size+1)) data
  change (out.extract q.pos (q.pos+q.len)).extract old.size (old.size+raw.size+1) = _ at whole
  simp only [ByteArray.extract_extract,tailBytes] at whole
  have size : q.len=old.size+raw.size+1 := by simpa [ByteArray.size_push,Nat.add_assoc] using len
  rw [←size,Nat.min_self] at whole
  have slice : out.extract (q.pos+old.size) (q.pos+old.size+raw.size+1)=raw.push 0 := by
    simpa only [size,Nat.add_assoc] using whole
  unfold requestedCString visibleText
  cases found : StringTable.findNullFrom raw 0 0 with
  | none => rfl
  | some s => simp only [slice,beq_self_eq_true,need,ite_true,pure_bind,Option.getD_some]; rfl
end Patchelf.Research.Growth
#print axioms Patchelf.Research.Growth.countedName
