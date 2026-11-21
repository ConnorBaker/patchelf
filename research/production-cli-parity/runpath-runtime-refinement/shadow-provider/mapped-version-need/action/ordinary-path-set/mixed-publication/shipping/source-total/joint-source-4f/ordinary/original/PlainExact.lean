import FitStages
namespace Patchelf.Elf.ClassView
namespace MixedStage
open MixedStage
def finishFitted (input text : ByteArray) (page : Nat) (needed : Option ByteArray) :
    Option FittedInput → Except String ByteArray
  | none => .ok input
  | some st => fittedBody input text page needed st

private theorem bindExt {α β : Type} (x : Except String α) (g h : α → Except String β)
    (eq : ∀a, g a = h a) : (x >>= g) = (x >>= h) := congrArg (x >>= ·) (funext eq)

private theorem iteBind (q : Prop) [Decidable q] (l r : Except String α) (k : α → Except String β) :
    (if q then l else r) >>= k = (if q then l >>= k else r >>= k) := by split <;> rfl

private theorem bindBoth {α β : Type} {x y : Except String α} {g h : α → Except String β}
    (inputs : x = y) (k : ∀a, g a = h a) : (x >>= g) = (y >>= h) := by rw [inputs,funext k]

private theorem chooseExt (q : Prop) [Decidable q] (l l' r r' : Except String α)
    (hl : l = l') (hr : r = r') : (if q then l else r) = (if q then l' else r') := by rw [hl,hr]

set_option maxHeartbeats 1200000 in
set_option pp.deepTerms false in
set_option linter.unusedSimpArgs false in
theorem replaceSlot_stage (src text : ByteArray) (page : Nat) (mips : Bool) :
    replaceSlot src text false page none mips = fittedSource src text false page none >>= finishFitted src text page none := by
  unfold replaceSlot fittedSource
  simp only [Bool.false_eq_true,Option.isNone_none,setPathRefs,Option.getD_some,bind_assoc,Option.isSome_none,Bool.false_and,Bool.and_false,ite_false,Bool.false_or,Bool.not_false,Bool.or_false,pure_bind]
  repeat' (apply bindExt; intro)
  rename_i v dyn pool ds dy active i
  cases original : (StringTable.mk (pool.file.bytes src)).lookup
    (v.format.field src v.format.dynamic (dyn.file.pos+i*v.format.dynamic.size) .value) with
  | none => rfl
  | some oldText =>
    simp only [Bool.false_eq_true,ite_false,Option.isNone_none,setPathRefs,Option.getD_some,bind_assoc,iteBind,pure_bind,Bool.false_and,Bool.and_false,Bool.or_false,Bool.not_false,Bool.true_or,if_true]
    repeat' first | (with_reducible apply bindExt; intro) | (with_reducible apply chooseExt)
    all_goals try (with_reducible rfl)
    iterate 7
      all_goals first | (with_reducible apply bindBoth) | (with_reducible apply chooseExt) | skip
      all_goals first | (with_reducible rfl) | (try intro; skip)
    all_goals try (simp only [finishFitted,fittedBody,fittedFinish,bind_assoc,iteBind,Bool.false_eq_true,
      Option.isSome_none,Bool.false_and,Bool.and_false,ite_false,Bool.false_or,Bool.not_false,
      Bool.or_false,Option.getD_some,setPathRefs,pure_bind,Option.isNone_none,Bool.true_or,if_true])
    all_goals try (with_reducible rfl)
    all_goals try (rfl)
end MixedStage
end Patchelf.Elf.ClassView
#print axioms Patchelf.Elf.ClassView.MixedStage.replaceSlot_stage
