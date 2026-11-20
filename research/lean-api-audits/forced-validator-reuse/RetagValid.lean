import ModeImage
import Patchelf.Elf.GrowEOF
open Patchelf.Elf Patchelf.Elf.Layout
namespace OriginalComparison.ModeValidity
set_option maxHeartbeats 500000

def retag (force : Bool) (d : DynEntry) : DynEntry :=
  if d.tag = .rpath ∨ d.tag = .runpath then
    {d with tag := if force then .rpath else .runpath}
  else d

theorem retag_null (force : Bool) (d : DynEntry) :
    (retag force d).tag = .null ↔ d.tag = .null := by
  simp only [retag]; split <;> rename_i h
  · rcases h with h | h <;> cases force <;> simp [h]
  · rfl

theorem retag_ref (force : Bool) (d : DynEntry) :
    (retag force d).isStringRef = d.isStringRef := by
  simp only [retag]; split <;> rename_i h
  · rcases h with h | h <;> cases force <;> simp [DynEntry.isStringRef,h]
  · rfl

theorem valid_retag (e : ElfFile)
    (hVal : e.IsValid) (ds : StringTable) (dyn : Array DynEntry) (iDyn : Nat)
    (hDs : e.dynstr = some ds) (hDyn : e.dynamic = some dyn)
    (hIdx : e.dynamicIdx = some iDyn) (hBound : iDyn < e.sections.size)
    (f : DynEntry → DynEntry) (hnull : ∀ d, (f d).tag = .null ↔ d.tag = .null)
    (href : ∀ d, (f d).isStringRef = d.isStringRef)
    (hvalue : ∀ d, d.isStringRef = true → (f d).value = d.value) :
    (e.updateSectionContent iDyn (.dynamic (dyn.map f))).IsValid :=
  e.valid_mapDynamicReads hVal ds dyn iDyn hDs hDyn hIdx hBound f hnull href hvalue

end OriginalComparison.ModeValidity
