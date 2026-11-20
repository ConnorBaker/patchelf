import GrowthReadLaws
import Init.Control.Lawful.MonadAttach.Instances
namespace ElfDenotation.Growth.GrowRead
/-- Reuse ReaderT/Except's existing existential successful-return predicate. -/
abbrev Returned (r : GrowRead α) (x : α) : Prop :=
  MonadAttach.CanReturn (m := ReaderT Buffer (Except String)) (fun b => (r.run b).value) x

def attachRun (r : GrowRead α) (b : Buffer) : Outcome {x // Returned r x} :=
  let out := r.run b
  ⟨(MonadAttach.attach out.value).map (fun x => ⟨x.val,⟨b,x.property⟩⟩),out.support⟩

theorem attachRun_forget (r : GrowRead α) (b : Buffer) :
    (attachRun r b).value.map Subtype.val = (r.run b).value := by
  change Subtype.val <$> ((fun x => (⟨x.val,⟨b,x.property⟩⟩ : {x // Returned r x})) <$>
    MonadAttach.attach (r.run b).value) = _
  rw [Functor.map_map]
  exact WeaklyLawfulMonadAttach.map_attach

private theorem except_attach_ok (result : Except String α) (ok : result=.ok x) :
    MonadAttach.attach result=.ok ⟨x,ok⟩ := by
  cases result with
  | error e => cases ok
  | ok value => cases ok; rfl

theorem attachRun_ok (r : GrowRead α) (b : Buffer) (ok : (r.run b).value=.ok x) :
    (attachRun r b).value=.ok ⟨x,⟨b,ok⟩⟩ := by
  simp only [attachRun,except_attach_ok _ ok,Except.map]

def attach (r : GrowRead α) : GrowRead {x // Returned r x} where
  run := attachRun r
  bounded := r.bounded
  replay source target value success grows agrees := by
    have original := (attachRun_forget r source).symm.trans (congrArg (Except.map Subtype.val) success)
    have same := r.replay source target value.val original grows agrees
    have newRead := attachRun_ok r target (show (r.run target).value=.ok value.val by rw [same]; exact original)
    have oldRead := attachRun_ok r source original
    change Outcome.mk (attachRun r target).value (r.run target).support =
      Outcome.mk (attachRun r source).value (r.run source).support
    rw [newRead,oldRead]
    simp only [same]

theorem attach_forget (r : GrowRead α) (b : Buffer) :
    ((attach r).run b).value.map Subtype.val = (r.run b).value := attachRun_forget r b

theorem attach_support (r : GrowRead α) (b : Buffer) :
    ((attach r).run b).support = (r.run b).support := rfl

theorem attach_ok (r : GrowRead α) (b : Buffer) (ok : (r.run b).value=.ok x) :
    ((attach r).run b).value=.ok ⟨x,⟨b,ok⟩⟩ := attachRun_ok r b ok
end ElfDenotation.Growth.GrowRead
