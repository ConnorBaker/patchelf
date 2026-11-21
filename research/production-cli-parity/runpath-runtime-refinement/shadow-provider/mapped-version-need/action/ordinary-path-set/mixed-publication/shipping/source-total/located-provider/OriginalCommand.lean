import ChangedCommand
import OriginalRefusal
namespace MixedStorage
def fromOriginal (src newName : ByteArray) : Except String (PLift (Published src newName)) := do
  let ⟨prior⟩ ← Mixed.originalRefused src "$ORIGIN/a".toUTF8
  let ⟨publish⟩ ← afterPrior src newName
  return ⟨publish (fun p => prior p false)⟩
end MixedStorage
#print axioms MixedStorage.fromOriginal
