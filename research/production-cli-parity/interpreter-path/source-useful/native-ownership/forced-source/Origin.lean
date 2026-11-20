import Elected
namespace Patchelf.Research.TinyInterpreter
open Elf CLI
theorem originReady : EncodePreconditions original := by
  constructor
  · with_unfolding_all rfl
  · decide +kernel
  · constructor <;> rfl
  · intro i hi
    change i < 3 at hi
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;> decide +revert
  · intro i hi
    change i < 3 at hi
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
    · intro _; exact ⟨_,_,_,rfl,rfl⟩
    · intro impossible; cases impossible
    · intro impossible; cases impossible
  · decide
  · decide
  · decide
  · intro i hi
    change i < 3 at hi
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;> decide +revert
  · intro i hi
    change i < 3 at hi
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;> decide +revert


abbrev canonical := encode original

theorem originalSize : canonical.size = 512 := by
  rw [canonical,encode_size_eq]
  change encodedFileSize (prepLayoutForEncode (syncDtStrszInFile original)) = _
  rw [originReady.syncOk,prepLayoutForEncode_of_layoutAlreadyValid originReady.layoutOk]
  decide +kernel

theorem originalWindow : canonical.extract 288 292 = "./i".toUTF8.push 0 :=
  extract_encode_eq_section_writeContent original originReady.syncOk originReady.layoutOk originReady.spliceDisjoint 1 (by decide) (by decide) (by decide)

end Patchelf.Research.TinyInterpreter
