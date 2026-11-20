import OccurrenceCertified
import Swap
open Patchelf.Elf Patchelf.Elf.StoredNeeded Patchelf.Elf.NeededReplacement
open Patchelf.Research.NeededPublic
namespace VersionWord.Joint

structure PublicSwap (src : ByteArray) extends Realization src swap where
  actual : foreignReplaceWithSpelling src swap 4096 = .ok (emit src words)
  process : ∀ w, Reached src w →
    _root_.main ["--replace-needed","libchoice.so","other.so","--replace-needed","other.so",
      "libchoice.so","--output","published.elf","input.elf"] w = command "published.elf" (emit src words) w

theorem selected (first : foreignReplace src pairs page = .error why)
    (second : replaceStoredOccurrences src pairs = .ok dst) :
    foreignReplaceWithSpelling src pairs page = .ok dst := by
  unfold foreignReplaceWithSpelling
  rw [first,second]
  rfl

def publishSwap (src : ByteArray) (early : ∃ why, foreignReplace src swap 4096 = .error why) :
    Except String (PublicSwap src) := do
  let r ← certify src swap
  let ⟨sp⟩ ← spelling
  let ⟨((),ss),cache⟩ ← marked ((noRuntimeCache src.size).run src)
  if ok : (src[4]? == some 1 || src[5]? == some 2) = true ∧ Licensed src r.words ss then
    have actual : foreignReplaceWithSpelling src swap 4096 = .ok (emit src r.words) := by
      obtain ⟨why,old⟩ := early
      exact selected old r.run
    return ⟨r,actual,fun w reached => literal_swap sp src r.words ss w reached ok.1 actual cache ok.2 r.operands⟩
  throw "source cache or ELF class is outside the foreign publication profile"
end VersionWord.Joint
