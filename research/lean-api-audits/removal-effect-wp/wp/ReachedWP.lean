import Std.Do
open Std.Do
namespace Patchelf.Research.ReachedWP
abbrev World := Void IO.RealWorld
abbrev Shape := PostShape.except IO.Error (.arg World .pure)

local instance : LawfulMonad IO := LawfulMonad.mk' IO
  (by
    intro α x; funext w
    change EST.bind x (fun a => EST.pure (id a)) w = x w
    cases h : x w <;> simp [EST.bind,h,EST.pure])
  (by intros; rfl)
  (by
    intro α β γ x f g; funext w
    change EST.bind (EST.bind x f) g w = EST.bind x (fun a => EST.bind (f a) g) w
    cases h : x w <;> simp [EST.bind,h])

scoped instance : WPMonad IO Shape where
  toLawfulMonad := inferInstance
  wp x := {
    trans := fun Q w => match x w with
      | .ok a w' => Q.1 a w'
      | .error e w' => Q.2.1 e w'
    conjunctiveRaw := by
      intro Q R; apply SPred.bientails.of_eq; ext w; cases h : x w <;> simp [h] }
  wp_pure _ := rfl
  wp_bind x f := by
    ext Q w
    simp only [PredTrans.apply_Bind_bind]
    change (match EST.bind x f w with | .ok a s => Q.1 a s | .error e s => Q.2.1 e s).down ↔ _
    cases h : x w <;> simp [EST.bind,h,PredTrans.apply]

def exactResult (r : EST.Out IO.Error IO.RealWorld α) : PostCond α Shape :=
  (fun a s => ⌜EST.Out.ok a s = r⌝,fun e s => ⌜EST.Out.error e s = r⌝,PUnit.unit)

theorem exact_iff (m : IO α) (w : World) (r : EST.Out IO.Error IO.RealWorld α) :
    ((wp m).apply (exactResult r) w).down ↔ m w = r := by
  change (match m w with | .ok a s => (exactResult r).1 a s | .error e s => (exactResult r).2.1 e s).down ↔ _
  cases h : m w <;> rfl

theorem bind_at (x : IO α) (k : α → IO β) (h : x w = .ok a s) (r : EST.Out IO.Error IO.RealWorld β) :
    ((wp (x >>= k)).apply (exactResult r) w).down ↔ k a s = r := by
  rw [WPMonad.wp_bind,PredTrans.apply_Bind_bind]
  change (match x w with | .ok b s' => (wp (k b)).apply (exactResult r) s' | .error e s' => (exactResult r).2.1 e s').down ↔ _
  rw [h]; exact exact_iff _ _ _

/-- Running a flag action exposes its final flag state only on success.
    Both exits retain the world at which the following IO observes them. -/
theorem state_bind_at (x : StateT σ IO α) (k : α × σ → IO β) (s : σ)
    (h : x.run s w = .ok v w') (r : EST.Out IO.Error IO.RealWorld β) :
    ((wp (x.run s >>= k)).apply (exactResult r) w).down ↔ k v w' = r := by
  rw [WPMonad.wp_bind,PredTrans.apply_Bind_bind]
  let q : PostCond α (.arg σ Shape) :=
    (fun a s' => (wp (k (a,s'))).apply (exactResult r), (exactResult r).2)
  change ((wp x).apply q s w).down ↔ _
  simp only [wp,PredTrans.pushArg,q,PredTrans.apply,StateT.run] at *
  rw [h]; exact exact_iff _ _ _
end Patchelf.Research.ReachedWP
