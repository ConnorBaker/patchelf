import PlainSourceCheck
import OriginalAdmission
import OriginalRoles
open Patchelf.Elf ClassView StoredNeeded CacheFitImage.TwoMode
namespace PlainVersions

/-- The version bind consumes only the original's four source resources.
Other independent resources of the public constructor retain their own scope. -/
def admitted (force : Bool) (src : ByteArray) (text dest file : String) :=
  proveOriginal force src text dest file (fun q valid table => deriveRoles q valid table) fun q _ _ pair _ => do
    let ⟨facts⟩ ← original q pair.1
    return ⟨sufficient q facts⟩

theorem original_success (h : (admitted force src text dest file).isOk = true) :
    ∃ out, originalSet force src text dest file=.ok out := by
  cases e : admitted force src text dest file with
  | error why => rw [e] at h; cases h
  | ok p => obtain ⟨out,ok,_⟩ := p.property; exact ⟨out,ok⟩
end PlainVersions
#print axioms PlainVersions.original_success
