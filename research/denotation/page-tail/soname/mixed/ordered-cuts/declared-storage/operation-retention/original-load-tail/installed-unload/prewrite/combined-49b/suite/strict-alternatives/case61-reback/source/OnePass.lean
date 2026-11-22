import Alternative
open Patchelf.Elf Patchelf.Elf.ClassView
namespace Reback

def joinedPut (g : Geometry) (src raw : ByteArray) (lo hi : Nat) (s : Span) (prior : Demands)
    (table : Schema) (base : Nat) (k : Slot) (n : Nat) : Except String Demands := do
  let w := table.locate k base
  let size := sizeOfPlan g src raw
  need (0 < w.len && w.within size && n < 256^w.len) "reback scalar does not fit"
  need ((List.range w.len).all fun j =>
    let p := w.pos+g.v.format.digit w.len j
    let digit := (n >>> (8*j)).toUInt8
    ((wants g src raw lo hi p).all (· == digit)) && ((originalBytes g src s p).all (· == digit)))
    "conflicting reback byte"
  return paint g.v.format w n prior

def planned (g : Geometry) (src raw : ByteArray) (force : Bool) (lo hi : Nat) (s : Span) :=
  writeWith src raw force g (seedByte g src raw) (joinedPut g src raw lo hi s)

private theorem parts {g src raw lo hi s prior table base k n out}
    (h : joinedPut g src raw lo hi s prior table base k n=.ok out) :
    license (wants g src raw lo hi) g.v.format (sizeOfPlan g src raw) () table base k n=.ok () ∧
    license (originalBytes g src s) g.v.format (sizeOfPlan g src raw) () table base k n=.ok () ∧
    shadowPut g.v.format (sizeOfPlan g src raw) prior table base k n=.ok out := by
  unfold joinedPut need at h
  dsimp only at h
  split at h <;> rename_i valid
  case isFalse => simp [bind,Except.bind] at h
  split at h <;> rename_i both
  case isFalse => simp [bind,Except.bind,pure,Except.pure] at h
  simp only [pure_bind] at h
  have one := List.all_eq_true.mp both
  have a : (List.range (table.locate k base).len).all (fun j =>
    ((wants g src raw lo hi ((table.locate k base).pos+g.v.format.digit (table.locate k base).len j)).all
      (· == (n >>> (8*j)).toUInt8))) = true := List.all_eq_true.mpr fun i hi => by have e := one i hi; simp only [Bool.and_eq_true] at e; exact e.1
  have b : (List.range (table.locate k base).len).all (fun j =>
    ((originalBytes g src s ((table.locate k base).pos+g.v.format.digit (table.locate k base).len j)).all
      (· == (n >>> (8*j)).toUInt8))) = true := List.all_eq_true.mpr fun i hi => by have e := one i hi; simp only [Bool.and_eq_true] at e; exact e.2
  simp [license,shadowPut,need,valid,a,b,bind,Except.bind,pure,Except.pure]
  exact Except.ok.inj h

theorem projections {g src raw force lo hi s q} (got : planned g src raw force lo hi s=.ok q) :
    rights g src raw force lo hi=.ok () ∧ keep g src raw force s=.ok () ∧ shadow g src raw force=.ok q := by
  let joint := joinedPut g src raw lo hi s
  have project (put : Unit → Schema → Nat → Slot → Nat → Except String Unit)
      (single : ∀ x table base k n y, joint x table base k n=.ok y → put () table base k n=.ok ()) :
      writeWith src raw force g () put=.ok () := by
    obtain ⟨u,ok,_⟩ := uniform src raw force g _ () joint put (fun _ _ => True) trivial
      (fun x _ s p k n _ y hy => ⟨(),single x s p k n y hy,trivial⟩) q got
    exact ok
  refine ⟨project _ (fun _ _ _ _ _ _ h => (parts h).1),project _ (fun _ _ _ _ _ _ h => (parts h).2.1),?_⟩
  obtain ⟨z,ok,eq⟩ := uniform src raw force g _ _ joint (shadowPut g.v.format (sizeOfPlan g src raw))
    Eq rfl (fun x _ _ _ _ _ e y h => e ▸ ⟨y,(parts h).2.2,rfl⟩) q got
  exact eq ▸ ok
end Reback
