import ReferenceCover
import Patchelf.Elf.MappedPathSet
open Patchelf.Elf Patchelf.Elf.ClassView StoredNeeded
namespace NixReference

/-- The existing d18 source-selected slot already carries the shared word license. -/
theorem slot_effect (slot : MappedPathSet.VersionSlot src)
    (covered : Covered src [(slot.span,slot.bytes)] obsolete []) (width : live.size = 32)
    (present : query slot.bytes live = true) :
    let out := emit src [(slot.span,slot.bytes)]
    query out obsolete = false ∧ query out live = true ∧
      ∀ r ∈ slot.reads, r.bytes out = r.bytes src := by
  exact ⟨absent ⟨slot.licensed.1,by simp⟩ covered,
    planned_query (area := slot.span) width slot.licensed (by simp) present,
    fun _ member => emit_read slot.licensed member⟩

/-- This adds only application reference resources to an already elected original
slot. It does not repeat election, recompute licensing, or read a target. -/
def slotResource (src : ByteArray) (slot : MappedPathSet.VersionSlot src)
    (obsolete live : ByteArray) : Except String (PLift (
      let out := emit src [(slot.span,slot.bytes)]
      query out obsolete = false ∧ query out live = true ∧
        ∀ r ∈ slot.reads, r.bytes out = r.bytes src)) := do
  let covered ← qualify src [(slot.span,slot.bytes)] obsolete []
  if width : live.size = 32 then
    if present : query slot.bytes live = true then
      return ⟨slot_effect slot covered.down width present⟩
    else throw "intentional reference missing from original slot plan"
  else throw "live reference must contain32bytes"
end NixReference
#print axioms NixReference.slot_effect
#print axioms NixReference.slotResource
