import LivePlan
import OrdinaryFitFields
import FittedPayload
import OrdinaryCleanup
open Patchelf Patchelf.Elf Patchelf.CLI ClassView MappedPathSet StoredNeeded CanonicalFitting
open PackageRpath PackageRpath.Fitting
namespace PackageRpath.Ordinary
def fittingCleanup (s : Selection) (src text : ByteArray) (old : PathNameSource) (os : Payload.Original src) :
    let out := s.image {forceRpath := true} src text
    Except String (PLift ((cleanup src old out).toOption.getD out = out)) := do
  if skip : supported old = false ∨ bounded old = false then
    return ⟨Patchelf.Research.Fitting.ordinary_cleanup src _ old skip⟩
  let ws := OrdinaryRetained.fields s src text
  let ⟨geo⟩ ← Research.Soname.demand (s.lo ≤ s.hi ∧ s.poolAt+s.hi < src.size ∧ s.tagAt+8 ≤ src.size)
    "fitted slot or tag outside original"
  let ⟨tag⟩ ← Research.Soname.demand (Licensed src (tagPlan s) [OrdinaryRetained.slot s]) "tag changes original slot"
  let ⟨frame⟩ ← Research.Soname.demand (Licensed src ws (DormantFrame.footprint src os.format)) "changed source view"
  let seen := (DormantFrame.view_emit_footprint src ws os.format os.encoding frame).trans os.header
  let ⟨fixed⟩ ← CleanupProof.Live.qualify src old ws ⟨frame.1,by simp⟩ os.v seen
  return ⟨OrdinaryRetained.same s src text geo.1 geo.2.1 geo.2.2 tag ▸ fixed⟩
end PackageRpath.Ordinary
