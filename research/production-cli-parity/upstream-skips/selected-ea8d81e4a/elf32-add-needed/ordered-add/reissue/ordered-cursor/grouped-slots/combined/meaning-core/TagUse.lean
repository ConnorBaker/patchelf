import Patchelf.CLI.Flags
import Tagged
open Patchelf Elf CLI ClassView OrderedAdd StoredNeeded
namespace DependencyComparison
theorem removeRoles (src out : ByteArray) (q : Span) (drop : List ByteArray) :
    checkDependencyRoles src out q (.request [] drop []) (keptDynamicStrings drop false) =
      checkDependencyRoles src out q (.request [] drop []) (DependencyEdit.request [] drop []).tagged := by
  congr 1; funext r; exact (DependencyEdit.removal_tagged drop r).symm

theorem groupedRoles (src out : ByteArray) (q : Span) (a : FlagArgs) :
    let add := a.byteStrings "--add-needed"
    let drop := a.byteStrings "--remove-needed"
    let e := DependencyEdit.request add drop a.replacements
    checkDependencyRoles src out q e (fun rs => addedDynamicStrings add <|
      (keptDynamicStrings drop false rs).map fun (tag,n) => (tag,if tag==1 then rename a.replacements n else n)) =
    checkDependencyRoles src out q e e.tagged := by
  dsimp only
  congr 1; funext r; exact (DependencyEdit.request_tagged _ _ _ r).symm
end DependencyComparison
#print axioms DependencyComparison.groupedRoles
