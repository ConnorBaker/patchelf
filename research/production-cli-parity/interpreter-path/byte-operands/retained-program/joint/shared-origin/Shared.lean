import Patchelf.Elf.PoolGrowth

namespace Patchelf.Elf

theorem encodeEditWith_previous (pageSize? : Option Nat) (before edited : ElfFile) (source : Option ByteArray := none) : encodeEditWith pageSize? before edited source = (
  let placed := (PoolGrowth.extend? before edited).getD edited
  let placed := (source.bind (coverDynamicGrowth? · before placed)).getD placed
  let growth := lostMappings before placed
  let input := syncDtStrszInFile placed
  let prepare := fun shared => prepLayoutForEncodeWith pageSize? input growth
    (fun target => syncDtAddrTagsInFile target (placedAddress before target)) shared
  let compact := prepare false
  -- Retain a successful compact table and its permissions before considering
  -- additional physical padding to accommodate an image-base loader.
  let table := if compact.header.phoff == input.header.phoff then compact else Id.run do
    let align := max (pageSize?.getD 0) (maxPtLoadAlign input.phdrs)
    let some base := relocatedTableBase? input align (currentFileEnd input) (maxPtLoadVaddrEnd input.phdrs)
      | return compact
    let pos := compact.header.phoff.val
    let stop := pos + compact.phdrs.size * Layout.phdrSize
    if compact.phdrs.any (fun h => h.type == Layout.PhType.PT_LOAD && h.flags &&& 4 != 0 &&
        h.vaddr.val == base + h.offset.val && h.offset.val ≤ pos && stop ≤ h.offset.val + h.filesz.val)
      then return compact
    return prepare true
  encodeBody table
  ) := rfl

theorem encodeWithTable_unmoved {page : Option Nat} {e : ElfFile} {growth : Option (Array Bool)}
    {sync : ElfFile → ElfFile}
    (h : (prepLayoutForEncodeWith page (syncDtStrszInFile e) growth sync).header.phoff =
      (syncDtStrszInFile e).header.phoff) :
    encodeWithTable page e growth sync = encodeWith page e growth sync := by
  simp [encodeWithTable, encodeWith, h]

#print axioms encodeEditWith_previous
#print axioms encodeWithTable_unmoved

end Patchelf.Elf
