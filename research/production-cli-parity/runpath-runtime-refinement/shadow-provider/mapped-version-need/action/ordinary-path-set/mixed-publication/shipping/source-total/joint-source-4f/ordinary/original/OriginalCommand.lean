import ChangedCommand
import OriginalRefusal
namespace MixedStorage
def fromOriginal (src : ByteArray) : Except String (PLift (Published src)) := do
  let ⟨prior⟩ ← Mixed.originalRefused src "$ORIGIN/a".toUTF8
  let ⟨publish⟩ ← afterPrior src
  return ⟨publish (fun p => prior p false)⟩
end MixedStorage
#print axioms MixedStorage.fromOriginal
