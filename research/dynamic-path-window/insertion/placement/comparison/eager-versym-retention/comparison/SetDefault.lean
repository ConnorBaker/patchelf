import RelocationChoice
namespace ElfDenotation.RelocationNames
open Growth LocalRoles RoleCore SymbolRunpathChoice
set_option linter.concreteInstances false
/-- Literal frozen 241d2672 command body, including error precedence and messages. -/
theorem set_default_body [QueryPolicy] (src : Buffer) (text : Text) :
    set src text = (do
  let p ← prepare src
  let c ← SymbolRunpathChoice.capture src
  let stored := if clear p (storedRanges p) then SymbolRunpathChoice.stored c text
    else .error "stored RUNPATH overlaps relocation/name observation"
  match stored with
  | .ok x => return x
  | .error _ =>
    if clear p (freshRanges p text) then SymbolRunpathChoice.fresh c text
    else throw "fresh RUNPATH overlaps relocation/name observation") := rfl
end ElfDenotation.RelocationNames
