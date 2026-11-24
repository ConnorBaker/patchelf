import WholeNix
import WholeWheel
open Lean.Order Comparison
example {src file old new path} :
    WheelCall.usingPath PriorWheel.retainedPath src file old new path ⊑ Wheel.construct src file old new path :=
  (flat_iff ..).2 wheel
example {m : Type → Type} {σ} [Monad m] [MonadLiftT m (StateM σ)] [LawfulMonadLiftT m (StateM σ)]
    {src} (eligible : ByteArray → m Bool) (state : σ) :
    nixBefore src eligible state ⊑ NixFixup.construct src eligible state :=
  (flat_iff ..).2 (nix eligible state)
