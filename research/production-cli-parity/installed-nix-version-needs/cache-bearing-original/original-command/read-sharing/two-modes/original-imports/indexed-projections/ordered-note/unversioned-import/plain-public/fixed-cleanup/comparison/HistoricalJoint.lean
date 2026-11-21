import JointInclusion
import PairInclusion
namespace CacheFitImage.TwoMode
def historicalSet (force : Bool) (src : ByteArray) (text dest file : String) :=
  previousWithPair force (actualPhase force) src text dest file
    (fun q valid v h => BeforeComparison.oldSourceModePairAt q valid v h)
theorem keep_joint (old : historicalSet force src text dest file = .ok w) :
    originalSet force src text dest file = .ok w :=
  both_keep force (actualPhase force) src text dest file _ _
    (fun q valid v h r good => BeforeComparison.pair_included q valid v h r good) old
end CacheFitImage.TwoMode
#print axioms CacheFitImage.TwoMode.keep_joint
