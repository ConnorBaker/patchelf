import Patchelf.CLI.Flags
open Patchelf.CLI
namespace DebugEligibility

/-- Any number of debug switches at any interior split preserves normal SET eligibility. -/
theorem insert (a : FlagArgs) (before after : List String) (n : Nat) :
    ({a with flags := before ++ List.replicate n "--debug" ++ after}).ordinaryPathSet =
      ({a with flags := before ++ after}).ordinaryPathSet := by
  simp [FlagArgs.ordinaryPathSet, FlagArgs.pathValue, List.all_append, List.all_replicate]

end DebugEligibility
#print axioms DebugEligibility.insert
