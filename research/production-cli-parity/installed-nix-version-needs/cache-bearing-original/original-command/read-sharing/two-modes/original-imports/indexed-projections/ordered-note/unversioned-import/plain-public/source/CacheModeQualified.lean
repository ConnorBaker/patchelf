import CacheModeCommand
import DefaultPhase
import PlainPhase
namespace CacheFitImage.TwoMode

def versionedPhase : (force : Bool) → Phase force
  | true => forcedPhase
  | false => fun src text dest a mid parsed => slotStage false src text dest a mid parsed fun plan => do
      let ⟨step⟩ ← CacheFitImage.defaultPhase src text a mid plan rfl
      return ⟨fun debug => step debug (.common (Patchelf.Elf.ResolutionCache.Projection.kept a.after))⟩

def actualPhase (force : Bool) : Phase force := fun src text dest a mid parsed =>
  match versionedPhase force src text dest a mid parsed with
  | .ok fitted => .ok fitted
  | .error why =>
    match plainPhase force src text dest a mid parsed with
    | .ok fitted => .ok fitted
    | .error _ => .error why

def originalSet (force : Bool) (src : ByteArray) (text dest file : String) :=
  qualifyCommand force (actualPhase force) src text dest file

end CacheFitImage.TwoMode
#print axioms CacheFitImage.TwoMode.originalSet
