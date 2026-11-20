import MovedPool
open Patchelf.Elf
namespace VersionSupport.MovedPool

private def useShared (page : Option Nat) (input compact : ElfFile) : Bool :=
  if compact.header.phoff == input.header.phoff then false else
    let align := max (page.getD 0) (maxPtLoadAlign input.phdrs)
    match relocatedTableBase? input align (currentFileEnd input) (maxPtLoadVaddrEnd input.phdrs) with
    | none => false
    | some base =>
      let pos := compact.header.phoff.val
      let stop := pos + compact.phdrs.size*Layout.phdrSize
      if compact.phdrs.any (fun h => h.type == Layout.PhType.PT_LOAD && h.flags &&& 4 != 0 &&
        h.vaddr.val == base+h.offset.val && h.offset.val ≤ pos && stop ≤ h.offset.val+h.filesz.val) then false else true

def selected (page : Option Nat) (src : ByteArray) (before edited : ElfFile) : Bool :=
  let grown := (PoolGrowth.extend? before edited).getD edited
  let placed := (coverDynamicGrowth? src before grown).getD grown
  useShared page (syncDtStrszInFile placed) (planned page src before edited false)

theorem selected_bytes (page : Option Nat) (src : ByteArray) (before edited : ElfFile) :
    encodeEditWith page before edited (some src) =
      encodeBody (planned page src before edited (selected page src before edited)) := by
  unfold encodeEditWith encodeWithTable selected planned useShared
  dsimp only [Option.bind_some,Id.run,bind,pure]
  split
  · rfl
  · generalize relocatedTableBase? _ _ _ _ = base
    cases base with
    | none => rfl
    | some base =>
      dsimp only
      split <;> rfl
end VersionSupport.MovedPool
#print axioms VersionSupport.MovedPool.selected_bytes
