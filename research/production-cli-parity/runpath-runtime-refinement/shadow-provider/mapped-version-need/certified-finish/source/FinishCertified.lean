import FinishSource
import CandidateOperands
import CheckedMeaning
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded Patchelf.Elf.NeededReplacement
namespace VersionWord

/-- Certification of the production finalization stage, from its two input files.
    The validator never passes its proposed destination to a reader. -/
def certifyFinish (src candidate : ByteArray) (pairs : List Names) (name : ByteArray) :
    Except String {out // finishForeign src candidate pairs = .ok out ∧
      MappedRequirements.repair src candidate pairs = .ok out ∧
      MappedRequirements.check src out pairs = .ok () ∧ Meaning src out pairs} := do
  let r ← prepareFinish src candidate pairs name
  let ⟨retains⟩ ← OperandFrame.capture src candidate r.words
  return ⟨emit candidate r.words,r.finish retains,r.repair,r.checked,checked_meaning r.checked⟩

/-- Neither source inspection calls the production finalizer or reads its destination. -/
def admits (src candidate : ByteArray) (pairs : List Names) (name : ByteArray) : Bool :=
  match prepareFinish src candidate pairs name with
  | .error _ => false
  | .ok r => (OperandFrame.capture src candidate r.words).isOk

theorem useful (admitted : admits src candidate pairs name = true) :
    ∃ out, finishForeign src candidate pairs = .ok out ∧
      MappedRequirements.repair src candidate pairs = .ok out ∧ Meaning src out pairs := by
  unfold admits at admitted
  split at admitted
  · contradiction
  · rename_i r _
    cases h : OperandFrame.capture src candidate r.words with
    | error _ => simp [h,Except.isOk,Except.toBool] at admitted
    | ok e => exact ⟨_,r.finish e.down,r.repair,checked_meaning r.checked⟩

end VersionWord
