import FitStages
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

set_option maxHeartbeats 2000000 in
set_option pp.deepTerms false in
theorem replaceSlot_stage (src old text : ByteArray) (page : Nat) :
    replaceSlot src text false page (some old) = fittedSource src text false page (some old) >>= finishFitted src text page (some old) := by
  unfold replaceSlot fittedSource
  simp only [bind_assoc,Option.isSome_some,ite_true]
  repeat' (apply bindExt; intro)
  rename_i v dyn pool ds dy active i
  cases original : (StringTable.mk (pool.file.bytes src)).lookup
    (v.format.field src v.format.dynamic (dyn.file.pos+i*v.format.dynamic.size) .value) with
  | none => rfl
  | some oldText =>
    simp only [bind_assoc,iteBind,pure_bind]
    repeat' first | (with_reducible apply bindExt; intro) | (with_reducible apply chooseExt)
    all_goals try (with_reducible rfl)
    iterate 7
      all_goals first | (with_reducible apply bindBoth) | (with_reducible apply chooseExt) | skip
      all_goals first | (with_reducible rfl) | (try intro; skip)
    all_goals try rfl
end Patchelf.Elf.ClassView
#print axioms Patchelf.Elf.ClassView.replaceSlot_stage
