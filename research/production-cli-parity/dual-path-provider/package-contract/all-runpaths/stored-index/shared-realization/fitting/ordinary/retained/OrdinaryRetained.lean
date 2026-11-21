import OrdinaryFitFields
import ModeChecked

open Patchelf Patchelf.Elf Patchelf.CLI ClassView MappedPathSet StoredNeeded
open StoredRunpath RetagPackage CanonicalFitting PackageRpath.Fitting
namespace OrdinaryRetained

/-- Applies to the original coordinates returned by the ordinary forced SET selector. -/
def selected (s : Selection) (src text : ByteArray) :
    let out := s.image {forceRpath := true} src text
    Except String {old : PathNameSource // pathNameSource src = .ok (some old) ∧
      check src old text true out = .ok out ∧ src ≠ out ∧
      (normalize old.meaning == setMeaning old.meaning text true) = false ∧
      VersionSupport.VersionReads src out old} := do
  let ⟨geo⟩ ← Research.Soname.demand (s.lo ≤ s.hi ∧ s.poolAt+s.hi < src.size ∧ s.tagAt+8 ≤ src.size)
    "fitted slot or tag outside original"
  let ⟨frame⟩ ← Research.Soname.demand (Licensed src (tagPlan s) [slot s]) "tag changes original slot"
  let ⟨old,h⟩ ← VersionSupport.ModeChecked.checkedFromPlan src text true (fields s src text)
    ⟨s.poolAt,s.hi+1⟩ s.lo (s.hi-s.lo)
  return ⟨old,same s src text geo.1 geo.2.1 geo.2.2 frame ▸ h⟩

#print axioms selected
end OrdinaryRetained
