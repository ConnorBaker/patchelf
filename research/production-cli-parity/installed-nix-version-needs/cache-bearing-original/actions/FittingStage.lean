import PreparedFile
open Patchelf Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded Patchelf.CLI
namespace Patchelf.Elf.ResolutionCache.Phases
open OriginalComparison ForceCLI
structure FittedStage (src text : ByteArray) (dest : String) (pe : ParsedElf) where
  plan : Source (singleOptions dest false) src text pe.elf
  header : ElfHeader
  validation : ModeImage.Checked src plan.words header
  changed : src ≠ emit src plan.words
  relocation : retainRuntimeRelocations src (emit src plan.words) = .ok ()
  chosen : let rows := (pe.elf.dynamic.getD #[]).filter (·.isRpathish)
    (decide (rows.size > 1) || rows.any fun r => r.tag != .rpath &&
      (pe.elf.dynstr.bind (·.lookup r.value.toNat)).any (fun old => text.size ≤ old.size)) = true

def fittingStage (src text : ByteArray) (dest : String) (pe : ParsedElf) :
    Except String (FittedStage src text dest pe) := do
  let ⟨h,hread⟩ ← peek "invalid original typed header" (Parse.parseHeader src)
  let ⟨plan,roles,_,see,check,diff,_,_,_⟩ ← OriginalComparison.checked (singleOptions dest false) src text pe.elf
  let validation ← ModeImage.validateOriginal src plan.words h ⟨plan.license.1,by simp⟩
    hread plan.v.dynstr plan.poolIdx plan.lo plan.hi plan.slot.span.len text true
  let rows := (pe.elf.dynamic.getD #[]).filter (·.isRpathish)
  if chosen : (decide (rows.size>1) || rows.any fun r => r.tag != .rpath &&
      (pe.elf.dynstr.bind (·.lookup r.value.toNat)).any (fun old => text.size ≤ old.size))=true then
    have rel : retainRuntimeRelocations src (emit src plan.words) = .ok () := by
      obtain ⟨_,_,_,_,_,_,r,_⟩ := VersionSupport.Fitting.publication_facts see diff check
      exact r
    return ⟨plan,h,validation,diff,rel,chosen⟩
  throw "fitting stage requires a selected original conversion"
end Patchelf.Elf.ResolutionCache.Phases
