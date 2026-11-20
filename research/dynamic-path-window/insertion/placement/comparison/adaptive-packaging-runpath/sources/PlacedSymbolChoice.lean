import PlacedPoolReadback
import SymbolChoiceSource
namespace ElfDenotation.PlacedSymbolChoice
open Growth LocalRoles RoleCore SymbolRunpathChoice RuntimeSymbolBindings

def guard (c : Context src) (extra : Ranges → Bool) (writes : Ranges) :=
  clear c writes && extra writes

structure Result (c : Context src) (text : Text) (extra : Ranges → Bool) where
  plan : PlacedPoolChoice.Plan src text (guard c extra)
  effect : Effect src plan.result.target text

variable {src : Buffer} {c : Context src} {text : Text} {extra : Ranges → Bool}

def Result.target (r : Result c text extra) : Buffer := r.plan.result.target
def Result.index (r : Result c text extra) : Fin (256^8) := ⟨r.plan.idx,r.plan.resources.index⟩

def fromPlan (c : Context src) (p : PlacedPoolChoice.Plan src text (guard c extra)) :
    Result c text extra := by
  refine ⟨p,?_⟩
  have checked := Bool.and_eq_true_iff.mp p.checked
  have inputs := p.inputs
  have same := Except.ok.inj (c.inputRead.symm.trans inputs.1)
  exact c.finish checked.1 p.frame (by simpa only [same] using inputs.2) p.pathEffect

def run (c : Context src) (text : Text) (extra : Ranges → Bool) :
    Except String (Result c text extra) :=
  fromPlan c <$> PlacedPoolChoice.choose src text (guard c extra)

theorem useful (p : PlacedPoolChoice.Plan src text (guard c extra)) :
    ∃ r, run c text extra = .ok r := by
  have good := PlacedPoolChoice.choose_useful p
  cases chosen : PlacedPoolChoice.choose src text (guard c extra) with
  | error err => rw [chosen] at good; cases good
  | ok selected => exact ⟨fromPlan c selected,by rw [run,chosen]; rfl⟩

theorem Result.checked (r : Result c text extra) :
    extra (PlacedPoolChoice.writes r.plan.payload r.plan.owner text r.plan.idx) = true :=
  (Bool.and_eq_true_iff.mp r.plan.checked).2

theorem Result.inputs (r : Result c text extra) :
    readInput r.target = .ok (append c.runtime r.index) := by
  have same := Except.ok.inj (c.inputRead.symm.trans r.plan.inputs.1)
  simpa only [Result.target,Result.index,same] using r.plan.inputs.2

theorem Result.frame (r : Result c text extra) :
    Framed src r.target (PlacedPoolChoice.writes r.plan.payload r.plan.owner text r.plan.idx) := r.plan.frame

theorem Result.pathEffect (r : Result c text extra) :
    RunpathChoice.Effect src r.target text := r.plan.pathEffect
end ElfDenotation.PlacedSymbolChoice
