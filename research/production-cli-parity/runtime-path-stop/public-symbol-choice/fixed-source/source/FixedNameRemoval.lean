import QualifiedNameRemoval
import GeneralCounts
namespace Patchelf.Elf.ClassView.RuntimePathStop
/-- The only input to the executable qualification is the original file.
    Its symbol counts follow both hash schemes and both AArch64 relocation roles. -/
def fixedNames (src : ByteArray) := qualifyNames generalCounts src

theorem fixed_name_removal (hit : (fixedNames src).isOk = true) :
    ∃ r dst names, read src = .ok r ∧ remove src = .ok dst ∧
      read dst = .ok {r with rows := r.rows.filter DynamicRows.retained} ∧
      pathSymbolNames src = .ok (some names) ∧ pathSymbolNames dst = .ok (some names) ∧ remove dst = .ok dst :=
  qualified_name_removal hit
end Patchelf.Elf.ClassView.RuntimePathStop
#print axioms Patchelf.Elf.ClassView.RuntimePathStop.fixed_name_removal
