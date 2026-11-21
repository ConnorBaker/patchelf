import SourceLayout
open Patchelf Elf ClassView Fields
namespace Patchelf.Research.Growth
theorem atLeast (n a : Nat) : n ≤ Layout.roundUp n a := by
  unfold Layout.roundUp
  split
  · exact Nat.le_refl _
  · rename_i nz
    have rr := Nat.mod_add_div (n+a-1) a
    have rem := Nat.mod_lt (n+a-1) (by omega : a>0)
    rw [Nat.mul_comm a ((n+a-1)/a)] at rr
    omega

theorem fit_after (o : Origins) (src text : ByteArray) (page : Nat)
    (rs : FitsGeometry o.v src (o.area src text) page (fun _ => False)) :
    o.cut src ≤ src.size ∧ (o.move src text).file.pos+(o.move src text).payload.size ≤
      src.size+advance o.v src (o.area src text) page := by
  let a := o.area src text
  have pos : a.pos=o.cut src := rfl
  have m := atLeast (o.cut src) (o.align src)
  have len := show a.len=(o.move src text).file.pos+(o.move src text).payload.size-o.cut src from rfl
  have org : (o.move src text).file.pos=Layout.roundUp (o.cut src) (o.align src) := rfl
  change _ ∧ _ ≤ src.size+advance o.v src a page
  by_cases b : free o.v src a=true
  · have bb : a.pos+a.len≤src.size := by
      have h := b
      simp only [free,Span.within,Bool.and_eq_true,decide_eq_true_eq] at h
      exact h.1.1
    rw [advance,if_pos b]
    omega
  · have z : free o.v src a=false := Bool.eq_false_iff.mpr b
    obtain ⟨cut,_,_,_,_⟩ := rs.2.2 z
    have bound : a.pos≤src.size := by
      simp only [Bool.and_eq_true,decide_eq_true_eq] at cut
      exact cut.1
    simp only [advance,z,Bool.false_eq_true,if_false]
    have fits := atLeast a.len (alignment o.v src a.pos page)
    omega
end Patchelf.Research.Growth
