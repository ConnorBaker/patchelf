import Common
open Editor Header Dynamic FileReading
namespace Comparison
theorem wheel {src file old new path} :
    PreservesSuccess (WheelCall.usingPath PriorWheel.retainedPath src file old new path)
      (Wheel.construct src file old new path) := by
  change PreservesSuccess (WheelCall.usingPath PriorWheel.retainedPath src file old new path) (WheelCall.usingPath Wheel.retainedPath src file old new path)
  unfold WheelCall.usingPath
  apply bindSame; rintro ⟨first,ha,hb⟩
  apply bindSame; rintro ⟨second,hc⟩
  exact bindBoth pathRows (fun _ => identical _)

end Comparison
