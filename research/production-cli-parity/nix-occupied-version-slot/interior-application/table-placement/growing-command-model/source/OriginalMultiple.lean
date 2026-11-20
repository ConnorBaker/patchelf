import OriginalResources
import MultipleCapture
import OrdinaryRefusal
open Patchelf Patchelf.Elf Encoder Patchelf.CLI FileTrailer
namespace FixedOrigin
def Resources.multiple (a : Resources {} src text) (gapOffset := 1) : Except String
    (PLift (replaceMultiplePathsBytes {} src a.file.parsed.elf text = .ok (.bytes (encodeBody a.table.placed)))) := do
  let h := a.file.resources
  let route ← Multiple.capture h
  let ⟨fail⟩ ← ruleOutOrdinary src a.file.parsed.elf (h.edited false) none gapOffset
  have ne : (gaps src a.file.parsed.elf).isEmpty = false := by unfold gaps; rw [a.q.single]; rfl
  have eq := choose_prepared {} src a.file.parsed.elf (h.edited false) ne a.old a.table.useful (fail a.ps)
    (a.q.accepted ((Payload.planned _).trans a.projection) a.headers a.programs)
  return ⟨(Multiple.multiple_exact h route).trans (congrArg (fun bs => Except.ok (RunResult.bytes bs)) (route.shared.trans eq))⟩
end FixedOrigin
#print axioms FixedOrigin.Resources.multiple
