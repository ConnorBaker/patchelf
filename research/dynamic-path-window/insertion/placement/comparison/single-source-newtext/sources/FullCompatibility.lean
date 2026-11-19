import RawAcceptance
import CompareRetained
namespace ElfDenotation.SingleSourceRetained
open Growth LocalRoles

theorem all_retained_outcomes (source : Buffer) (text : RoleCore.Text) :
    (SourceRetainedNewText.set source text).toOption = (set source text).toOption := by
  rw [set,SourceRetainedNewText.set,gate_exact]
  cases checked : SourceRetainedNewText.admit source text with
  | error _ => rfl
  | ok _ => exact SingleSourceNewText.all_outcomes source text
end ElfDenotation.SingleSourceRetained
