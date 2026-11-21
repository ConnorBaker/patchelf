import JointVersion
import OriginalAdmission
import OriginalRoles
open Patchelf.Elf ClassView StoredNeeded CacheFitImage.TwoMode
namespace VersionedPublication
/-- Source admission predicts the exact bytes of the literal command. -/
def admitted (force : Bool) (src : ByteArray) (text dest file : String) :=
  proveOriginal force src text dest file (fun q valid table => deriveRoles q valid table)
    fun q valid _ roles _ => JointVersion.source src (q.a.f.words++q.b.x.val) roles.1 roles.2.1 valid
end VersionedPublication
#print axioms VersionedPublication.admitted
