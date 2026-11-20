import BytesAt
import NoteMemoryView
namespace Patchelf.Research.TinyInterpreter
open Elf Elf.ClassView

private theorem sliced (b : ByteArray) (i j : Nat) (h : i ≤ j) (k : j ≤ b.size) :
    (b.toByteSlice i j).toByteArray = b.extract i j := by
  simp [ByteArray.toByteSlice,h,k,ByteSlice.toByteArray,ByteSlice.size,ByteSlice.start,
    ByteSlice.stop,ByteSlice.byteArray,Nat.add_sub_of_le h]

theorem gapSlice : (output.toByteSlice 291 292).toByteArray = ⟨#[0]⟩ := by
  rw [sliced _ _ _ (by decide) (by rw [total]; decide)]
  apply ByteArray.ext_getElem
  · simp [ByteArray.size_extract,total]; rfl
  · intro i hi _
    have keep := gap
    simp only [ByteArray.size_extract,total] at hi
    have iz : i = 0 := by omega
    subst i
    rw [ByteArray.getElem_extract]
    exact (getElem?_eq_some_iff.mp keep).2

theorem pathBytes : output.extract 512 516 = newPath := by
  have agree := congrArg (fun (bs : ByteArray) => bs.extract 0 4) encodedPath
  rw [show (fun (bs : ByteArray) => bs.extract 0 4) (output.extract 512 517) = output.extract 512 516 by
    simp only [ByteArray.extract_extract]; rfl] at agree
  exact agree

theorem terminator : output[516]? = some 0 := by
  have agree := congrArg (fun (bs : ByteArray) => bs[4]?) encodedPath
  change (output.extract 512 517)[4]? = _ at agree
  rw [DormantFrame.extract_at _ _ _ _ (by decide)] at agree
  exact agree

theorem designation : programInterpreterDesignates output proposed.phdrs[0] newPath = true := by
  have same : (output.toByteSlice 512 516 == newPath.toByteSlice) = true := by
    change ((_ : ByteSlice).toByteArray == (_ : ByteSlice).toByteArray) = true
    rw [sliced _ _ _ (by decide) (by rw [total]; decide),pathBytes]
    rfl
  change (true && true && decide (517 ≤ output.size) &&
    (output.toByteSlice 512 516 == newPath.toByteSlice) &&
    (output[516]? == some 0) && (output[516]? == some 0)) = true
  rw [total,same,terminator]
  rfl

#print axioms designation
end Patchelf.Research.TinyInterpreter
