import Observed
namespace Patchelf.Research.TinyInterpreter
open Elf CLI

def watched (src : ByteArray) : PathProgramRead :=
  let h := original.phdrs[2]
  ⟨2,h,src.toByteSlice 291 292,Thunk.mk fun _ => payloadMapping original h,.opaque⟩

theorem one {α β ε : Type} (x : α) (init : β) (step : α → β → Except ε (ForInStep β)) :
    forIn #[x] init step = (step x init >>= fun | .done z => pure z | .yield z => pure z) := by
  rw [←Array.forIn_toList]; change forIn [x] init step = _
  simp only [List.forIn_cons, List.forIn_nil]
  rfl

private theorem bne_self (b : ByteArray) : (b != b) = false := by
  cases b with | mk xs => change (!(xs == xs)) = false; rw [beq_self_eq_true]; rfl

set_option linter.unusedSimpArgs false in
set_option maxRecDepth 8192 in
theorem retained (src : ByteArray) (old : (src.toByteSlice 291 292).toByteArray = ⟨#[0]⟩) :
    restorePathProgramReadsIn #[watched src] proposed output false ".interp" = .ok output := by
  have unchanged : (output.toByteSlice 291 292 != (watched src).bytes) = false := by
    change (!( ((output.toByteSlice 291 292).toByteArray) == (src.toByteSlice 291 292).toByteArray)) = false
    rw [gapSlice,old]; rfl
  have rows := (decodeRoundtripWitness_of_preconditions proposed moved.isValid ready).shdrs_decode
  simp (config := {zeta := true}) only [restorePathProgramReadsIn, ↓rows, ↓one]
  let r := watched src
  have elect : proposed.phdrs[r.index]? = some r.header := by rfl
  have role : r.role = .opaque := rfl
  have guard : (output.toByteSlice r.header.offset.val (r.header.offset.val + r.header.filesz.val) != r.bytes) = false := unchanged
  have row : (r.header.write != r.header.write) = false := bne_self _
  have mapping : (payloadMapping proposed r.header != r.mapping.get) = false := by
    change (payloadMapping proposed original.phdrs[2] != payloadMapping original original.phdrs[2]) = false
    decide +kernel
  dsimp only [r] at elect role guard row mapping
  generalize outEq : output = b at guard ⊢
  simp only [↓elect,↓role,↓guard,↓row,↓mapping, Bool.false_or,Bool.false_eq_true,if_false,Bool.not_false,if_true]

  with_unfolding_all rfl

#print axioms retained
end Patchelf.Research.TinyInterpreter
