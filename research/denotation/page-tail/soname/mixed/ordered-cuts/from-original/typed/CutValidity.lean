import PoolEdit
import CutLayout
open Patchelf Elf OriginalField CLI ClassView Encoder MappedPathSet
namespace CutValidity

def source (src raw : ByteArray) (pe : ParsedElf) (s : PathNameSource) (rows rs : Array DynEntry)
    (ds : StringTable) (i k d : Nat) (other : Option Nat) (area : Span) (rr : Array DynEntry)
    (acc : Nat → Bool) (ht : pe.elf.dynamic=some rows) (hds : pe.elf.dynstr=some ds)
    (nz : ds.bytes.isEmpty=false)
    (updated : editPathRows src pe.elf ds rows i other raw ⟨.runpath,ds.bytes.size.toUInt64⟩=.ok rs)
    (elected : table (layout pe.elf (dynamicTableImage pe.elf rs (some (ds.appendPathBytes raw).toTable)) s) i=
      some (d,area,i,rr,⟨.runpath,ds.bytes.size.toUInt64⟩))
    (chosen : choose i (rr.eraseIdxIfInBounds i).size acc=some k) :
    Except String (PLift ((cutImage (layout pe.elf (dynamicTableImage pe.elf rs (some (ds.appendPathBytes raw).toTable)) s)
      d rr i k ⟨.runpath,ds.bytes.size.toUInt64⟩ acc).IsValid)) := do
  let ⟨space⟩ ← require (pe.elf.phdrs.size+1<UInt16.size) "no room for an additional program header"
  let ⟨sep⟩ ← require (pe.elf.dynstrIdx≠some pe.elf.header.shstrndx.toNat) "shared section-name table"
  let ⟨active⟩ ← require (∀ h : i<rows.size, (rows[i]'h).tag≠.null) "selected original row is the terminator"
  have ⟨edit,pool,headers⟩ := typedEdit _ _ _ _ _ _ _ _ pe.isValid hds ht nz sep active updated
  have placed := layout_valid _ _ s edit pool (headers ▸ space)
  return ⟨cut_valid _ _ _ _ _ _ _ _ elected placed (by change DynTag.runpath≠.null;decide) chosen⟩
end CutValidity
#print axioms CutValidity.source
