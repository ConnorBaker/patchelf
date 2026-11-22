import Runtime
import Patchelf.Elf.PathSymbolNames
import Patchelf.Elf.DynamicSection
namespace RetagPackage
open Patchelf.Elf ClassView

def suppressDefault (r : PathNameRole) :=
  (lastTag? r.rows Prod.fst DynTag.flags1.encodeU64.toNat).any
    (fun row => row.2 &&& DF_1_NODEFLIB.toNat != 0)

/-- The context supplies the fallback entries still eligible after suppression,
    including any elected cache hit outside the system directories. -/
def Context.providerFor (c : Context D O) (withoutDefaults : List D) (r : PathNameRole) (n : Nat) :=
  (refStrings r.pool r.rows).map fun refs =>
    {c with fallback := if suppressDefault r then withoutDefaults else c.fallback}.provider n refs

theorem providerFor_eq (c : Context D O) (withoutDefaults : List D) (a b : PathNameRole) (n : Nat)
    (refs : refStrings a.pool a.rows = refStrings b.pool b.rows)
    (policy : suppressDefault a = suppressDefault b) :
    c.providerFor withoutDefaults a n = c.providerFor withoutDefaults b n := by
  simp only [Context.providerFor,refs,policy]

theorem providerFor_resident (c : Context D O) (remaining : List D) (r : PathNameRole) (n : Nat)
    (rows : refStrings r.pool r.rows = .ok refs)
    (occurrence : (refs.filter (·.1 == 1))[n]? = some (1,raw))
    (loaded : c.resident (c.expandName raw) = some target) :
    c.providerFor remaining r n = .ok (some (some target)) := by
  simp [Context.providerFor,rows,Context.provider,occurrence,Context.searchName,loaded,Except.map]

#print axioms providerFor_resident
#print axioms providerFor_eq
end RetagPackage
