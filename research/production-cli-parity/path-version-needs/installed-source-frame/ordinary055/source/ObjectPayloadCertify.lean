import ObjectPayloadSupport
import Dirty
open Patchelf.Elf Patchelf.Elf.ClassView StoredNeeded
namespace VersionSupport

def payloadFrameSource (src : ByteArray) (ws : Words) (v : View) (layers : List LoadPages) (area : Span)
    (one : (s : Span) → Except String (PLift (physical src ws s))) :
    Except String (PLift (PayloadFrame src ws v layers area)) := do
  match h : layers.reverse.find? (fun p => p.fileVA.overlaps area || p.zeroVA.overlaps area) with
  | some page =>
    if z : page.readable && page.zeroVA.pos ≤ area.pos &&
        area.pos+area.len ≤ page.zeroVA.pos+page.zeroVA.len then
      return ⟨by simp only [PayloadFrame,h,z,↓reduceIte]⟩
    else
      let ⟨frame⟩ ← virtualFrame src ws v layers area.pos area.len one
      return ⟨by simpa only [PayloadFrame,h,z,↓reduceIte] using frame⟩
  | none =>
    let ⟨frame⟩ ← virtualFrame src ws v layers area.pos area.len one
    return ⟨by simpa only [PayloadFrame,h] using frame⟩

def payloadResource (src : ByteArray) (ws : Words) (v : View) (layers : List LoadPages)
    (objects : List ObjectLocation) (one : (s : Span) → Except String (PLift (physical src ws s))) : Except String (PLift
      ((∀ obj ∈ objects, ∀ area, obj.file = some area → physical src ws area) ∧
       ∀ obj ∈ objects, PayloadFrame src ws v layers obj.memory)) := do
  let ⟨files⟩ ← allFacts (P := fun obj : ObjectLocation => ∀ area, obj.file = some area → physical src ws area)
    (fun obj => do
      match h : obj.file with
      | none => return ⟨by intro area impossible; simp [h] at impossible⟩
      | some area =>
        let ⟨licensed⟩ ← one area
        return ⟨by intro other equal; obtain rfl := Option.some.inj (h.symm.trans equal); exact licensed⟩) objects
  let ⟨memory⟩ ← allFacts (fun obj => payloadFrameSource src ws v layers obj.memory one) objects
  return ⟨files,memory⟩
end VersionSupport
#print axioms VersionSupport.payloadFrameSource
#print axioms VersionSupport.payloadResource
