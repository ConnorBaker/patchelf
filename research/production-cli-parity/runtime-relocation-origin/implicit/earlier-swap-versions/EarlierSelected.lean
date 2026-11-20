import FinishRejected
import EarlierGNU
import OriginalObservations
import NoteFrameCapture
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded Patchelf.Elf.NeededReplacement
open Patchelf.Elf.ClassView.NeededRoleRows
namespace VersionWord.Joint

def earlierRejected (src : ByteArray) (pairs : List Names) :
    Except String (PLift (∀ page, ∃ reason, foreignReplace src pairs page = .error reason)) := do
  let ⟨ws,standard⟩ ← storedPlan src pairs
  let first ← physicalOnly src ws pairs
  let repair ← earlierGNU src ws pairs first
  let combined := repair.extra ++ ws
  let last ← physicalOnly src combined pairs
  let vers ← versionAfter src combined pairs last.v last.world last.cv last.pages last.origins last.main last.opened
  let ⟨ns,sn,cn⟩ ← NoteSelectors.capture src combined
  let ⟨((),_),cache⟩ ← record ((noRuntimeCache src.size).run src)
  let ⟨_,seen⟩ ← record (interpret src)
  have fixed := repair.fromReadings ⟨ns,sn,cn⟩ vers.definitions.repair vers.check
  have fails := finishRejected first.refused fixed last.refused
  let names := first.names.flatMap fun rows => rows.toList.filterMap fun (t,n) => if t == 1 then some n else none
  match eq : effectivePairs pairs names with
  | _::_::_ => return ⟨storedRefusal standard first cache seen eq fails⟩
  | _ => throw "earlier fitting branch might realize this request"
end VersionWord.Joint
