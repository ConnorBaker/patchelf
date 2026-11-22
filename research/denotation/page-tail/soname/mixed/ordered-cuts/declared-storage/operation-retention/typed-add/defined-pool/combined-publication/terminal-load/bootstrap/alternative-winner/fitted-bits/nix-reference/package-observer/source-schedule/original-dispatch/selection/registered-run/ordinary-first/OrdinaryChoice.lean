import Patchelf.CLI.Flags
open Patchelf Patchelf.Elf Patchelf.CLI
namespace OrdinaryChoice

theorem noOffer (a opts path input) :
    selectStored a opts path input none = ordinaryFlagInput a opts path input := by
  rfl

theorem approved (a opts path input ready refuse)
    (h : checkFileContext opts input ready.1 = .ok ()) :
    commitPrepared a opts path input ready refuse = commitChecked a opts path input ready h := by
  unfold commitPrepared
  split <;> simp_all

theorem rejected (a opts path input ready refuse why)
    (h : checkFileContext opts input ready.1 = .error why) :
    commitPrepared a opts path input ready refuse = refuse (IO.userError why) := by
  unfold commitPrepared
  split <;> simp_all

theorem offered (a opts path input choose ready) (h : admittedStored? a opts input choose = some ready) :
    selectStored a opts path input (some choose) =
      ordinaryFlagInput a opts path input (fun why => match why with
        | .userError _ => commitChecked a opts path input ready.val ready.property
        | _ => throw why) := by
  unfold selectStored
  apply congrArg (fun reject => ordinaryFlagInput a opts path input reject)
  funext why
  cases why <;> simp [h]

theorem declined (a opts path input choose) (h : admittedStored? a opts input choose = none) :
    selectStored a opts path input (some choose) = ordinaryFlagInput a opts path input := by
  unfold selectStored
  apply congrArg (fun reject => ordinaryFlagInput a opts path input reject)
  funext why
  cases why <;> simp [h]

end OrdinaryChoice
