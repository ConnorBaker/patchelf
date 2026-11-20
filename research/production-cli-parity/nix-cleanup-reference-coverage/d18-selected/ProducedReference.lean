import SlotReference
import ProducedSource
open Patchelf Patchelf.Elf Patchelf.Elf.ClassView
namespace DirectFitting

theorem Produced.references (q : Produced opts src path e)
    (covered : NixReference.Covered src [(q.slot.span,q.slot.bytes)] obsolete [])
    (width : live.size = 32) (present : NixReference.query q.slot.bytes live = true) :
    let out := StoredNeeded.emit src [(q.slot.span,q.slot.bytes)]
    CLI.replacePathRowsBytes opts src e path = .ok (.bytes out) ∧
    NixReference.query out obsolete = false ∧ NixReference.query out live = true ∧
    ∀ r ∈ q.slot.reads, r.bytes out = r.bytes src :=
  ⟨q.result.1, NixReference.slot_effect q.slot covered width present⟩

end DirectFitting
#print axioms DirectFitting.Produced.references
