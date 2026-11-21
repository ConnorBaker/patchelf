import ReplaceEffect
import ScheduleEq
set_option linter.unnecessarySimpa false
open Patchelf Elf CLI ClassView StoredNeeded NeededReplacement ClassView.NeededRoleRows
namespace CursorProvider
def narrowed (src : ByteArray) (ws : Words) : Except String {small : Words // emit src small=emit src ws} := do
  let small := ws.filterMap fun (s,b) =>
    if s.bytes src==b then none else some (⟨s.pos+4,s.len-4⟩,b.extract 4 b.size)
  let ⟨h⟩ ← needProof (agreesOn src small ws ∧ agreesOn src ws small) "row assignments disagree"
  return ⟨small,sameWrites h.1 h.2⟩
end CursorProvider
