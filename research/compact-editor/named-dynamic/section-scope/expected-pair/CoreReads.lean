import Retaining
open Editor Header Dynamic
open private Image image from Editor.Dynamic
namespace Compare

private def priorRet : RetireReader := fun b v => Previous.retirement v.val b

private theorem retireEq : priorRet = chosenRet := by
  funext b v spans refs req keep
  exact (retirement_same v.property spans refs req keep).symm

private theorem ownersEq : entryPair Previous.entryOriginal = chosenOwners := by
  funext b v
  exact (pair v.property).symm

/-- The strict previous writer evaluated with its previous named selections and
    retirement calculation returns the exact selected bytes or diagnostic. -/
theorem core_readers (src : ByteArray) (req : Request) (page : Option Nat) (keep : Bool) :
    Subtype.val <$> previousCore priorRet Previous.entryOriginal retireEq src req page keep =
    edit src req page keep := by
  rw [previousFactored, factored _ _ retireEq ownersEq]
  rfl

end Compare
