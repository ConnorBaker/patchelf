import Patchelf.CLI.Flags
open Patchelf Elf ClassView CLI PathOccurrences
namespace PriorEvidence
def original (src raw : ByteArray) (force : Bool) : Except String Evidence := do
  let same := fun _ : Unit => (memorySamePath src raw force).isOk
  match pathNameSource src with
  | .error message =>
    if message == "unterminated dynamic table" && same () then return .memoryIdentity
    if (separateDebugPath src).isOk then return .separateDebug
    throw message
  | .ok roles =>
    let unread := fun (role : PathNameRole) => role.strings.any fun (tag,text) => pathTag tag && text.isNone
    if roles.any (fun s => s.worlds.any fun (_,rs) => rs.any unread) && same () then return .memoryIdentity
    return .registered roles

attribute [local irreducible] pathNameSource memorySamePath separateDebugPath
theorem same (src raw force) : original src raw force = PathOccurrences.evidence src raw force := by
  unfold original PathOccurrences.evidence
  cases pathNameSource src <;> rfl
end PriorEvidence
