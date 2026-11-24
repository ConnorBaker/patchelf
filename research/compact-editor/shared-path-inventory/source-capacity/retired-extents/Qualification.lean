import Editor.Dynamic
namespace Editor.Dynamic
private abbrev kept {P : ByteArray → Prop} (keep : Bool) (x : {b : ByteArray // P b}) : Option ByteArray :=
  if keep then some x.val else none

private theorem sameBind (x : Except String ν) {f : ν → Except String α} {g : ν → Except String β}
    {a : α → γ} {b : β → γ} (h : ∀ i, (f i).map a = (g i).map b) :
    (x >>= f).map a = (x >>= g).map b := by
  cases x with
  | error e => rfl
  | ok i => exact h i

local macro "sharedCall" : tactic => `(tactic| (apply sameBind; intro z; first
  | (guard_hyp z : Subtype _; cases z)
  | (guard_hyp z : Prod _ _; cases z)
  | skip))

theorem sameResult (src : ByteArray) (req : Request) (page : Option Nat) (keep : Bool) :
    (legacyRealize src req page keep).map (kept keep) = (realize src req page keep).map (kept keep) := by
  unfold legacyRealize realize
  repeat' sharedCall
  dsimp only []
  split <;> repeat' sharedCall
  all_goals repeat' first | split | (with_reducible rfl)
  all_goals first | rfl | subst keep; rfl
/-- Exact errors in both modes, and exact prior output bytes when keeping the old sections. -/
theorem edit_qualification (src req page keep) :
    (Subtype.val <$> legacyRealize src req page keep).map (fun out => if keep then some out else none) =
    (edit src req page keep).map (fun out => if keep then some out else none) :=
  calc
    _ = (legacyRealize src req page keep).map (kept keep) := by cases legacyRealize src req page keep <;> rfl
    _ = (realize src req page keep).map (kept keep) := sameResult src req page keep
    _ = _ := by unfold edit; cases realize src req page keep <;> rfl
end Editor.Dynamic

#print axioms Editor.Dynamic.edit_qualification
