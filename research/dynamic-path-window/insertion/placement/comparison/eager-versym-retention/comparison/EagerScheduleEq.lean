import BeforeVersym
import EagerVersym
namespace ElfDenotation.EagerVersym
open Growth Growth.FormatSpec ScalarDescriptionProbe TypedRelocations RuntimeRoles
theorem refactoring (v : View src) : observeView v = BeforeVersym.observeView v := by
  have same : versionAt v = BeforeVersym.versionAt v := rfl
  cases he : selector v.entries 0x6ffffff0 <;>
    (try (rename_i a; have _ : Option Nat := a; cases a)) <;>
    cases hm : v.main <;> cases hp : v.plt <;>
    simp [observeView,BeforeVersym.observeView,queries,schedule,roleData,hm,hp,same,he,bind_assoc]
  all_goals rfl
end ElfDenotation.EagerVersym
