import SymbolPairs
import TraceUses
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.Encoder FixedOrigin.GrowingNames.Transport
namespace FixedOrigin.GrowingNames.SymbolTrace
def encoded (m : PlannedView t) (s : PathNameSource)
    (seen : pathNameSource (encodeBody t) = .ok (some s)) : E (Observation (encodeBody t) s) := by
  let z : FileTrailer.Interval := ⟨0,0⟩
  have read : pathNameSource (filled ByteArray.empty t z) = .ok (some s) := by simpa only [z,zeroFilled] using seen
  simpa only [z,zeroFilled] using planned m ByteArray.empty z (Nat.le_refl _) (Nat.zero_le _) (zeroClear t) s read

def compare (text : ByteArray) (a : Observation src s) (b : Observation dst t) :
    E (PLift (Symbols s t)) := do
  let some dyn := s.linked[0]? | throw "missing linked DYNAMIC"
  let some (_,i) := dyn.rows.find? (·.1 == 29) | throw "missing original RUNPATH"
  fromObservations text i a b
end FixedOrigin.GrowingNames.SymbolTrace
#print axioms FixedOrigin.GrowingNames.SymbolTrace.compare
