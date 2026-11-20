import LayoutValue
namespace Patchelf.Research.TinyInterpreter
open Elf CLI
theorem ready : EncodePreconditions proposed := by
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
    change i < 4 at hi
    rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega) with rfl|rfl|rfl|rfl <;> decide +revert
  · intro i hi
    change i < 3 at hi
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;> decide +revert

theorem encoded (src : ByteArray) (opts : Options) (pg : opts.pageSize = some 16)
    (mask : interpreterMove src original newPath = some #[false,true,false]) :
    interpreterBytes opts src original newPath = .ok (encode proposed) := by
  have chosen := selected_layout
  unfold choose at chosen
  unfold interpreterBytes
  rw [mask, pg, encode_eq, ready.syncOk, prepLayoutForEncode_of_layoutAlreadyValid ready.layoutOk]
  cases srcA : Adapter.ofElfFile original with
  | error e => simp [srcA,Bind.bind,Except.bind] at chosen
  | ok tv =>
    simp only [srcA,Bind.bind,Except.bind,Pure.pure,Except.pure,Except.ok.injEq] at chosen
    simp [encodeWith,chosen,Except.mapError,Bind.bind,Except.bind,Pure.pure,Except.pure]

theorem reopened : parse (encode proposed) = .ok moved := parse_encode_roundtrip moved ready
set_option maxRecDepth 8192 in
theorem validated : validateBytes (encode proposed) = .ok () := by
  rw [validateBytes,reopened]; with_unfolding_all rfl

#print axioms encoded
#print axioms validated
end Patchelf.Research.TinyInterpreter
