import StdFinalWriterControl
namespace ElfDenotation.ScheduleAudit.FinalWriterControl
open FinalWriter
theorem ordered_selector_control :
    ([patch 9,patch 1].findSome? (fun w => valueAt w 0),
     [patch 9,patch 1].findSomeRev? (fun w => valueAt w 0)) = (some 9,some 1) := by rfl
end ElfDenotation.ScheduleAudit.FinalWriterControl
