import RelocationPlan
namespace ElfDenotation.RelocationNames
-- The observation policy is intentionally an implicit module-wide parameter.
set_option linter.concreteInstances false
variable [QueryPolicy]
open Growth LocalRoles RoleCore SymbolRunpathChoice

def storedRanges (p : Plan src) := storedWrites p.input
def freshRanges (p : Plan src) (text : Text) :=
  freshWrites p.input ⟨p.sym.pool,p.sym.offset,p.sym.size⟩ text

/-- Source-only admission, with stored/fresh precedence applied after each
branch's own relocation and demanded-name footprint checks. This wrapper uses
the existing writers. Its full retention proof is the separate integration seam. -/
def set (src : Buffer) (text : Text) : Except String (SymbolRunpathChoice.Result src text) := do
  let p ← prepare src
  let c ← SymbolRunpathChoice.capture src
  let stored := if clear p (storedRanges p) then SymbolRunpathChoice.stored c text
    else .error "stored RUNPATH overlaps relocation/name observation"
  match stored with
  | .ok x => return x
  | .error _ =>
    if clear p (freshRanges p text) then SymbolRunpathChoice.fresh c text
    else throw "fresh RUNPATH overlaps relocation/name observation"
end ElfDenotation.RelocationNames
