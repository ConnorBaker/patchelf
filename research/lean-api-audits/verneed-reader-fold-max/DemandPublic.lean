import LargePublic
import Patchelf.CLI.PathOccurrences
namespace Patchelf.Elf.ClassView.PathVersionNeeds
def roleFast (src : ByteArray) (v : View) (r : PathNameRole) : Except String (List Demand) := do
  let entries ← MappedRequirements.demandRowsFolded v src r.layers r.rows r.pool
  return entries.map fun e => demand e.provider e.requirement


def atSourceFast (src : ByteArray) (s : PathNameSource) : Except String Meaning := do
  let linked ← sections src s.view
  let worlds ← s.worlds.mapM fun (page,roles) => do
    return (page,← roles.mapM (roleFast src s.view))
  return (linked,worlds)

def checkFast (src : ByteArray) (s : PathNameSource) (out : ByteArray) (target : PathNameSource) :
    Except String Unit := do
  if out == src then return
  need ((← atSourceFast src s) == (← atSourceFast out target)) "retained version requirements changed"
theorem role_eq : roleFast = role := by
  unfold roleFast role
  rw [MappedRequirements.demandRowsFolded_eq]
theorem atSource_eq : atSourceFast = atSource := by
  unfold atSourceFast atSource
  rw [role_eq]
theorem check_eq : checkFast = check := by
  unfold checkFast check
  rw [atSource_eq]
end Patchelf.Elf.ClassView.PathVersionNeeds
namespace Patchelf.Elf.ClassView.MappedPathSet
open Patchelf.Elf.ClassView
def checkElectedFast (src : ByteArray) (source target : PathNameSource) (text : ByteArray) (force : Bool)
    (out : ByteArray) (presentEmpty : Bool := false) : Except String ByteArray := do
  need (hasRequestRole source text) "no acquired DYNAMIC for requested path"
  need (normalize target.meaning == (if presentEmpty then someMeaning source.meaning text force
    else setMeaning source.meaning text force))
    "requested path or retained symbol/string meaning changed"
  need (policies target == policies source) "retained dynamic policy changed"
  retainChanged src out
  PathVersionNeeds.checkFast src source out target
  return out

theorem checkElectedFast_eq : @checkElectedFast = @checkElected := by
  unfold checkElectedFast checkElected
  rw [PathVersionNeeds.check_eq]
end Patchelf.Elf.ClassView.MappedPathSet
namespace Patchelf.CLI.PathOccurrences
open Patchelf.Elf ClassView
def checkFast (src : ByteArray) (s : PathNameSource) (raw : ByteArray) (force : Bool)
    (out : ByteArray) : Except String ByteArray := do
  let some target ← pathNameSource out | throw "missing emitted path roles"
  if !multiple s then
    let _ ← MappedPathSet.checkElectedFast src s target (InterpSection.visible raw) force out (raw.data.contains 0)
    checkCounted src s target raw force
  else
    checkCounted src s target raw force
    need (MappedPathSet.normalize target.meaning == (← goal src s raw force)) "published search-path occurrences differ"
    need (MappedPathSet.policies target == MappedPathSet.policies s) "retained dynamic policy changed"
    MappedPathSet.retainChanged src out
    PathVersionNeeds.checkFast src s out target
  return out

theorem checkFast_eq : checkFast = check := by
  unfold checkFast check
  rw [PathVersionNeeds.check_eq, MappedPathSet.checkElectedFast_eq]
  rfl
#print axioms checkFast_eq
end Patchelf.CLI.PathOccurrences
