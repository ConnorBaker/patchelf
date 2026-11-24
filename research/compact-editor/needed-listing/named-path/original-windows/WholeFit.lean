import Common
open Editor Header Dynamic FileReading
namespace Comparison
private theorem general (old new : type_of% @FitPath.fittingNames)
    (ok : ∀ b raw i g ns path room free fresh, PreservesSuccess (old b raw i g ns path room free fresh) (new b raw i g ns path room free fresh))
    {src path ns} : PreservesSuccess (FitCall.usingNames old src path ns) (FitCall.usingNames new src path ns) := by
  unfold FitCall.usingNames
  apply bindSame; intro s
  split
  case h_2 => exact identical _
  apply bindSame; rintro ⟨one⟩
  apply bindSame; rintro ⟨tables,hd⟩
  apply bindSame; rintro ⟨g,hg⟩
  apply bindSame; rintro ⟨room,free,safe,unchanged⟩
  apply bindSame; rintro ⟨obj,observed⟩
  exact bindBoth (ok _ _ _ _ _ _ _ _ _) (fun _ => identical _)

theorem fitting {src path ns} : PreservesSuccess (FitCall.usingNames PriorNix.fittingNames src path ns)
    (FitPath.fitting src path ns) := general _ _ (fun _ _ _ _ _ _ _ _ _ => pathNs)
end Comparison
