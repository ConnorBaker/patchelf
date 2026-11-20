import BackedObject
import OwnerWindow
open Patchelf.Elf ClassView Encoder
open FixedOrigin.Version Patchelf.Research.TablePlacement
namespace FixedOrigin.Objects.Independent

/-- Original decoded owner content plus the actual Adapter/growth preservation law. -/
def certifiedOwner (h : GrowRows.Source src e text)
    (r : TableResources page e (h.edited false)) : OwnerCallback src r.placed := fun old i => do
  let w ← Relocations.Independent.originalWindow h r i.val
  let original := e.sections[i.val]'w.bound
  let ⟨_⟩ ← ensure (old = ⟨original.offset.val,original.encodedSize⟩) "original owner coordinates"
  let ⟨_⟩ ← ensure (original.flags &&& 1 = 0) "original owner is writable"
  let ⟨sameIndex⟩ ← ensure (w.window.i.val = i.val) "placed owner section identity"
  let ⟨decoded⟩ ← ensure (old.bytes src = original.writeContent) "original decoded owner bytes"
  have chosen : w.window.i = i := Fin.ext sameIndex
  return ⟨decoded.trans (w.window.content.trans
    (congrArg (fun k : Fin r.placed.sections.size => r.placed.sections[k].writeContent) chosen))⟩
end FixedOrigin.Objects.Independent
#print axioms FixedOrigin.Objects.Independent.certifiedOwner
