import LayoutSlot
open Patchelf.Elf Patchelf.Elf.Adapter Patchelf.CLI
namespace Patchelf.Research.FittingSlot

structure FitBefore (src : ByteArray) (e : ElfFile) (v : ValidElfFile) (mode : Bool)
    (text : ByteArray) (pi dyn lo hi : Nat) : Prop where
  pool : SourceSize e pi v.dynstr.bytes.size
  templatePool : e.dynstr = some v.dynstr.toTable
  originalFields : NoopFields e v
  adapt : ofElfFile e = .ok v
  chosen : exclusivePath? src e v none (some text) = some (lo,hi)
  ordered : lo ≤ hi
  bound : hi < v.dynstr.bytes.size
  fits : text.size ≤ hi-lo
  row : ∃ (d : DynamicSection v.dynstr) (old : Fin v.dynstr.size), v.dynamic = some d ∧
    old.val = lo ∧ d.setRpathTag mode old = d
  table : e.dynamicIdx = some dyn
  rows : ∃ ds, e.dynamic = some ds
  inside : dyn < e.sections.size
  coherent : e.dynStrszCoherent
  layout : layoutAlreadyValid e = true
  poolCheck : requirePathPool src e = .ok ()
  nonempty : (e.dynstr.any (·.bytes.isEmpty) ||
    (e.dynamic.getD #[]).any (fun r => r.tag == .strsz && r.value == 0)) = false
  change : let paths := (e.dynamic.getD #[]).filter (·.isRpathish)
    (paths.size == 1 && paths[0]?.any (fun r => r.tag == (if mode then .rpath else .runpath) &&
       (e.dynstr.bind (·.lookup r.value.toNat)) == some text)) = false
  defs : e.sections.any (·.type == Layout.ShType.SHT_GNU_VERDEF) = false

end Patchelf.Research.FittingSlot
