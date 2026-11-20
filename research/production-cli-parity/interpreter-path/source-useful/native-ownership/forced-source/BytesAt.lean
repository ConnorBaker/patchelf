import LayoutParsed
namespace Patchelf.Research.TinyInterpreter
open Elf Elf.Encoder CLI

abbrev output := encode proposed
theorem total : output.size = 712 := by
  rw [output,encode_size_eq]
  change encodedFileSize (prepLayoutForEncode (syncDtStrszInFile proposed)) = _
  rw [ready.syncOk, prepLayoutForEncode_of_layoutAlreadyValid ready.layoutOk]
  decide +kernel

theorem encodedPath : output.extract 512 517 = newPath.push 0 := by
  exact extract_encode_eq_section_writeContent proposed ready.syncOk ready.layoutOk ready.spliceDisjoint 1 (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
theorem gapRead : Reader.readU8 output 291 = 0 := by
  rw [output,encode_eq,ready.syncOk,prepLayoutForEncode_of_layoutAlreadyValid ready.layoutOk,encodeBody_eq]
  rw [readU8_foldl_section_splice_preserved proposed.sections 291 292 _ ?_ 291 (by decide) (by decide) (by simp only [splice_size,zeroBytes_size]; decide +kernel)]
  · repeat rw [Reader.readU8_splice_disjoint] <;> try (simp only [splice_size,zeroBytes_size]; decide +kernel)
    with_unfolding_all rfl
    all_goals decide +kernel
  · intro i hi
    simp only [splice_size, zeroBytes_size]
    change i < 3 at hi
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;> decide +revert

theorem gap : output[291]? = some 0 := by
  have inRange : 291 < output.size := by rw [total]; decide
  have member := gapRead
  simpa [Reader.readU8,inRange,getElem?_def] using congrArg some member

#print axioms gap
end Patchelf.Research.TinyInterpreter
