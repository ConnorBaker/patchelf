import PairPublication
import ModePairAt
open Patchelf Patchelf.Elf ClassView StoredNeeded Patchelf.CLI
open ResolutionCache.Phases OriginalComparison.ForceCLI
namespace CacheFitImage

/-- Elect all resources from the original cache-bearing file and literal SET operand. -/
def qualifyCommand (src : ByteArray) (text dest file : String) :=
  withPair src text dest file (fun q valid v h => CacheRoleMode.sourceModePairAt q valid v h)

theorem literal_of_source (useful : (qualifyCommand src text dest file).isOk=true) :
    ∃ out, Publishes text dest file src out ∧ validateBytes out=.ok () ∧
      NoteResult src out ∧ ∃ s, pathNameSource src=.ok (some s) ∧
        MappedPathSet.check src s text.toUTF8 true out=.ok out := by
  cases plan : qualifyCommand src text dest file with
  | error e =>
    rw [plan] at useful
    exact Bool.noConfusion (show false=true from useful)
  | ok witness => exact ⟨witness.val,witness.property⟩

end CacheFitImage
#print axioms CacheFitImage.literal_of_source
