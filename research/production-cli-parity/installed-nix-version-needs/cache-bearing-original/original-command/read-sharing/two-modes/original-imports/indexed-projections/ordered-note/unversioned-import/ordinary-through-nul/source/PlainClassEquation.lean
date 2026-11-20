import FitStages
import ConversionSource
open Patchelf.Elf.ResolutionCache.Phases
namespace Patchelf.Elf.ClassView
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

private theorem ok_bind (a : α) (f : α → Except String β) : (Except.ok a >>= f) = f a := rfl

set_option maxHeartbeats 2000000 in
set_option linter.unusedSimpArgs false in
set_option pp.deepTerms false in
theorem replaceSlot_stage (src text : ByteArray) (page : Nat) (c : Conversion src text) (changed : (c.old == text)=false)
    (pages : c.v.i386Pages src = none) (wide : c.v.format.wide=true)
    (nodef : c.v.sections.any (·.kind == 0x6ffffffd) = false) :
    replaceSlot src text false page none = fittedSource src text false page none >>= finishFitted src text page none := by
  unfold replaceSlot fittedSource
  simp only [c.header,c.dynamic,c.strings,c.onePool,c.oneDyn,c.rows,c.chosen,c.value,changed,
    Bool.false_and,Bool.false_eq_true,ite_false,ok_bind,Option.isSome_none,bind_assoc,pure_bind]
  simp only [bind_assoc,iteBind,pure_bind,pages,Option.isNone_none,wide,nodef,Bool.not_true,Bool.false_and,ite_true,Bool.false_eq_true,ite_false]
  repeat' first | (with_reducible apply bindExt; intro) | (with_reducible apply chooseExt)
  all_goals try (with_reducible rfl)
  iterate 7
    all_goals first | (with_reducible apply bindBoth) | (with_reducible apply chooseExt) | skip
    all_goals first | (with_reducible rfl) | (try intro; skip)
  all_goals try rfl
  all_goals simp only [finishFitted,fittedBody,fittedFinish,pure_bind,bind_assoc,iteBind,Bool.false_eq_true,ite_false,ite_true,need]
  all_goals try (split <;> rfl)
end Patchelf.Elf.ClassView
#print axioms Patchelf.Elf.ClassView.replaceSlot_stage
