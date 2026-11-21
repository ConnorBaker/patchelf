import Retained
import Windows
open Patchelf Elf ClassView Fields
namespace Patchelf.Research.MipsGrowth
open DirectRelocations Columns

def windowCheck (p : PlacementImage) (m : Move) (es : List Assignment) (v w : View) (a n : Nat) : Prop :=
  match v.backing p.staged a n with
  | .error _ => False
  | .ok area => Frame p m es area ∧ Surfaced p area=area ∧
    ∀ i : Fin v.segments.size, QueryFields
      (v.format.field p.staged v.format.program (v.phBase i)) (plannedProgram p es w i)
      p.staged.size (p.staged.size+p.advance) a n

theorem checked_windows
    (good : ∀ q ∈ selectedWindows rows, windowCheck p m es v w q.1 q.2) :
    ∀ a n, Selected rows a n → ∃ area, v.backing p.staged a n=.ok area ∧
      Frame p m es area ∧ Surfaced p area=area ∧ ∀ i<v.segments.size,
        QueryFields (v.format.field p.staged v.format.program (v.phBase i))
          (plannedProgram p es w i) p.staged.size (p.staged.size+p.advance) a n := by
  intro a n selected
  have h := good (a,n) (selected_member selected)
  unfold windowCheck at h
  cases read : v.backing p.staged a n with
  | error why => simp only [read] at h
  | ok area =>
    simp only [read] at h
    exact ⟨area,rfl,h.1,h.2.1,fun i hi => h.2.2 ⟨i,hi⟩⟩
end Patchelf.Research.MipsGrowth
