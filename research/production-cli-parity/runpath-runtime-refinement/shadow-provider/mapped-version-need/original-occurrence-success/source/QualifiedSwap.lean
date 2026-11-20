import PublicSwap
import EarlierSelected
open Patchelf.Elf Patchelf.Elf.StoredNeeded Patchelf.Elf.NeededReplacement
open Patchelf.Research.NeededPublic
namespace VersionWord.Joint

/-- Evidence is computed entirely from the input. The filename and the two literal
    original spellings here select the concrete command for the reached-IO theorem. -/
def qualifySwap (src : ByteArray) : Except String (PublicSwap src) := do
  let ⟨earlier⟩ ← earlierRejected src swap
  publishSwap src (earlier 4096)

theorem original_public (available : (qualifySwap src).isOk) :
    ∃ out, foreignReplaceWithSpelling src swap 4096 = .ok out ∧ Effect src out swap ∧
      MappedRequirements.check src out swap = .ok () ∧
      ∀ world, Reached src world →
        _root_.main ["--replace-needed","libchoice.so","other.so","--replace-needed","other.so",
          "libchoice.so","--output","published.elf","input.elf"] world = command "published.elf" out world := by
  cases h : qualifySwap src with
  | error reason => simp [h,Except.isOk,Except.toBool] at available
  | ok r => exact ⟨_,r.actual,r.linked,r.observations.versions,r.process⟩
end VersionWord.Joint
#print axioms VersionWord.Joint.original_public
