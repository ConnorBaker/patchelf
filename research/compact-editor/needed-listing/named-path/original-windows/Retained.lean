import RetainedSource
open Editor Header Dynamic FileReading
namespace Comparison

abbrev oldFit := FitCall.usingNames PriorNix.fittingNames
private theorem action (old new : type_of% @FitPath.fitting)
    (ok : ∀ b t ns, PreservesSuccess (old b t ns) (new b t ns)) {rev src text} :
    PreservesSuccess (SlotCall.action old rev src text) (SlotCall.action new rev src text) := by
  unfold SlotCall.action
  apply bindSame; rintro ⟨⟨⟩,head⟩
  apply bindSame; rintro ⟨_ | ns,source⟩
  · exact identical _
  dsimp only
  split
  case h_2 => exact identical _
  apply bindSame; rintro ⟨shape,diff,literal,cache⟩
  exact bindBoth (ok _ _ _) (fun _ => identical _)

def OkPreserved (a b : Except String α) := ∀ v, a = .ok v → b = .ok v
private theorem setter (rev src text) :
    OkPreserved (SlotCall.setter oldFit rev src text) (Fit.qualifiedAction rev src text) := by
  change OkPreserved (SlotCall.setter oldFit rev src text) (SlotCall.setter FitPath.fitting rev src text)
  unfold SlotCall.setter
  intro x h
  split at h
  · rename_i y hOld
    rw [action _ _ (fun _ _ _ => fitting) y hOld]
    exact h
  · contradiction

theorem qualify {src text} : OkPreserved (SlotCall.file oldFit src text) (Fit.qualify src text) := by
  unfold SlotCall.file Fit.qualify
  intro x h
  cases hs : SlotCall.setter oldFit false src text with
  | error e => simp [hs,Except.map] at h
  | ok y =>
    rw [setter _ _ _ y hs]
    simpa [hs,Except.map] using h

private theorem same (x : Except String α) : OkPreserved x x := fun _ h => h
private theorem after {a b : Except String α} (yes : OkPreserved a b) (k : α → Except String β) :
    OkPreserved (a >>= k) (b >>= k) := by
  intro x h
  cases old : a with
  | error e => simp [old,bind,Except.bind] at h
  | ok y => rw [old] at h; rw [yes y old]; exact h

private theorem liftFrom (old new : type_of% @Fit.qualifiedAction)
    (yes : ∀ rev b t, OkPreserved (old rev b t) (new rev b t)) {src oracle} :
    OkPreserved (OldNix.withSetter old src oracle) (OldNix.withSetter new src oracle) := by
  unfold OldNix.withSetter
  split <;> dsimp only <;> first | exact same _ | (split <;> first | exact same _ | apply after; exact yes _ _ _)

theorem fromOriginal {src oracle} : OkPreserved (OldNix.withSetter (SlotCall.setter oldFit) src oracle)
    (NixFixup.fromOriginal src oracle) := liftFrom _ _ setter

end Comparison
