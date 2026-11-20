import PathEffect
import PackagingAppendUseful
namespace ElfDenotation.PackagingAppend
open Growth LocalRoles RoleCore
theorem observed_useful (qualified : UsefulFor watch src text) :
    ∃ result, runFor watch src text = .ok result ∧
      InsertPathEffect SymbolRunpathChoice.observe src result.middle (29,text) := by
  obtain ⟨result,ok⟩ := usefulFor qualified
  exact ⟨result,ok,result.effect⟩
end ElfDenotation.PackagingAppend
