import GrowingLayout
open Patchelf Elf Encoder CLI
namespace StoredPolicy
/-- The typed file chosen by the ordinary FORCE encoder. The two
    placement arguments here are exactly the ones used in encodeEditWith none. -/
def selectedTable (before edited : ElfFile) : ElfFile :=
  let placed := (PoolGrowth.extend? before edited).getD edited
  let input := syncDtStrszInFile placed
  let prepare := fun shared => prepLayoutForEncodeWith none input (lostMappings before placed)
    (fun target => syncDtAddrTagsInFile target (placedAddress before target)) shared
  let compact := prepare false
  if compact.header.phoff == input.header.phoff then compact else Id.run do
    let align := max 0 (maxPtLoadAlign input.phdrs)
    let some base := relocatedTableBase? input align (currentFileEnd input) (maxPtLoadVaddrEnd input.phdrs)
      | return compact
    let pos := compact.header.phoff.val
    let stop := pos + compact.phdrs.size * Layout.phdrSize
    if compact.phdrs.any (fun h => h.type == Layout.PhType.PT_LOAD && h.flags &&& 4 != 0 &&
        h.vaddr.val == base + h.offset.val && h.offset.val ≤ pos && stop ≤ h.offset.val + h.filesz.val)
      then return compact
    return prepare true

theorem selectedTable_eq (e u : ElfFile) : encodeEditWith none e u = encodeBody (selectedTable e u) := rfl
end StoredPolicy
