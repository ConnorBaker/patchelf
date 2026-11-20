import Certify
namespace AllFactsTrial
private theorem go_ok {P : α → Prop} (get : (x : α) → Except String (PLift (P x)))
    (xs rest : List α) (finish : (∀ x ∈ rest,P x) → ∀ x∈xs,P x)
    (ok : ∀ x∈rest,(get x).isOk=true) : (VersionSupport.allFacts.go get xs rest finish).isOk=true := by
  induction rest with
  | nil => rfl
  | cons x tl ih =>
    have first := ok x (by simp)
    cases h : get x with
    | error e => simp [h,Except.isOk,Except.toBool] at first
    | ok p =>
      simp only [VersionSupport.allFacts.go,h,bind,Except.bind]
      exact ih _ (fun y m => ok y (by simp [m]))

theorem each_ok {P : α → Prop} (get : (x : α) → Except String (PLift (P x)))
    (xs : List α) (ok : ∀ x ∈ xs,(get x).isOk=true) : (VersionSupport.allFacts get xs).isOk=true :=
  go_ok get xs xs id ok
end AllFactsTrial
