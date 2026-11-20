import CacheModeCommand
import DefaultPhase
namespace CacheFitImage.TwoMode

def actualPhase : (force : Bool) → Phase force
  | true => forcedPhase
  | false => fun src text _ a mid f => CacheFitImage.defaultPhase src text a mid f.plan rfl

def originalSet (force : Bool) (src : ByteArray) (text dest file : String) :=
  qualifyCommand force (actualPhase force) src text dest file

end CacheFitImage.TwoMode
#print axioms CacheFitImage.TwoMode.originalSet
