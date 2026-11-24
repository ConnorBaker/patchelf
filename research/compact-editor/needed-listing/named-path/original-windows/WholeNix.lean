import WholeFit
open Editor Header Dynamic FileReading
namespace Comparison
variable {m : Type → Type} {σ : Type} [Monad m] [MonadLiftT m (StateM σ)] [LawfulMonadLiftT m (StateM σ)]
omit [LawfulMonadLiftT m (StateM σ)] in
private theorem general (old new : type_of% @FitPath.fitting) (ok : ∀ b path ns, PreservesSuccess (old b path ns) (new b path ns))
    {src} (eligible : ByteArray → m Bool) (state : σ) :
    PreservesSuccess (NixCall.usingFitting old src eligible state) (NixCall.usingFitting new src eligible state) := by
  unfold NixCall.usingFitting
  apply bindSame; rintro ⟨⟨⟩,head⟩
  apply bindSame; rintro ⟨_ | ns,found⟩
  · exact identical _
  dsimp only
  split
  ·
    apply bindSame; rintro ⟨single,legacy⟩
    split <;> try exact identical _
    apply bindSame; rintro ⟨cache⟩
    exact bindBoth (ok _ _ _) (fun _ => identical _)
  · exact identical _

omit [LawfulMonadLiftT m (StateM σ)] in
theorem nixPlan {src} (eligible : ByteArray → m Bool) (state : σ) :
    PreservesSuccess (NixCall.usingFitting (FitCall.usingNames PriorNix.fittingNames) src eligible state)
      (NixFixup.planM src eligible state) := general _ _ (fun _ _ _ => fitting) eligible state

def nixBefore (src : ByteArray) (eligible : ByteArray → m Bool) (state : σ) :
    Option {p : NixFixup.PlanM src eligible state // p.assignment.Facts ∧ p.Published} := do
  let p ← NixCall.usingFitting (FitCall.usingNames PriorNix.fittingNames) src eligible state
  return ⟨p,p.assignment.observations,p.file⟩

theorem nix {src} (eligible : ByteArray → m Bool) (state : σ) :
    PreservesSuccess (nixBefore src eligible state) (NixFixup.construct src eligible state) :=
  bindBoth (nixPlan eligible state) (fun _ => identical _)
end Comparison
