import Patchelf.Elf.Validate
open Patchelf.Elf
namespace Audit
def typed912 (e : ElfFile) (preservedEmptySegments := false)
    (dynamicPool symbolPool : Option StringTable := e.dynstr) : Except ValidateFailure Unit :=
  let active := if preservedEmptySegments then { e with phdrs := e.phdrs.filter fun p =>
    !(p.filesz.val == 0 && p.memsz.val == 0 &&
      (p.type == Layout.PhType.PT_LOAD || (p.type == Layout.PhType.PT_DYNAMIC &&
        p.offset.val == 0 && p.vaddr.val == 0 && p.paddr.val == 0))) } else e
  if !decide (e.IsValid dynamicPool symbolPool) then .error .isValidFailed
  else if !decide e.sectionsNonOverlapping then .error .sectionsOverlapping
  else if !decide e.shdrSectionDisjoint then .error .sectionsOverlapping
  else if !decide e.ptInterpAgreement then .error .ptInterpAgreementFailed
  else if !decide active.ptDynamicAgreement then .error .ptDynamicAgreementFailed
  else if !decide active.segmentCongruence then .error .segmentCongruenceFailed
  else
    match firstOutOfLoadSection e with
    | some i => .error (.sectionFileOutsidePtLoad i)
    | none   => .ok ()


theorem typed_unchanged (e : ElfFile) (keep : Bool) (dp sp : Option StringTable) :
    validateElfFile e keep dp sp = typed912 e keep dp sp := rfl
#print axioms typed_unchanged
end Audit
