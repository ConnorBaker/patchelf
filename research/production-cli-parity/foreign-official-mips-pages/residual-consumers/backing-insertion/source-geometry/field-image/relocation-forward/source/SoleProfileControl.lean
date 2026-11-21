import SoleRetained
import Windows
open Patchelf Elf ClassView Fields
namespace Patchelf.Research.MipsGrowth.Sole
open DirectRelocations Columns
instance (rows count size va area i) : Decidable (SoleMapping rows count size va area i) :=
  decidable_of_iff (0<area.len ∧ area.within size ∧ rows i .kind=1 ∧ rows i .address≤va ∧
    va+area.len≤rows i .address+min (rows i .fileSize) (rows i .memorySize) ∧
    rows i .offset+va-rows i .address=area.pos ∧ ∀ j : Fin count, j≠i → rows j .kind≠1 ∨
      rows j .address+rows j .memorySize≤va ∨ va+area.len≤rows j .address)
    ⟨fun ⟨a,b,c,d,e,f,g⟩ => ⟨a,b,c,d,e,f,g⟩,fun h => ⟨h.nonempty,h.inside,h.kind,h.starts,h.ends,h.origin,h.others⟩⟩
def windowCheck (p : PlacementImage) (m : Move) (es : List Assignment) (v : View) (a n : Nat) : Prop :=
  match v.backing p.staged a n with
  | .error _ => False
  | .ok area => area.len=n ∧ Frame p m es area ∧ Surfaced p area=area ∧
    ∃ i : Fin (projected v p es).segments.size,
      SoleMapping (progs v p es) (projected v p es).segments.size (p.staged.size+p.advance) a area i

theorem checked_windows (good : ∀ q ∈ selectedWindows rows, windowCheck p m es v q.1 q.2) :
    ∀ a n, Selected rows a n → ∃ (area : Span) (i : Fin (projected v p es).segments.size),
      v.backing p.staged a n=.ok area ∧ area.len=n ∧ Frame p m es area ∧ Surfaced p area=area ∧
      SoleMapping (progs v p es) (projected v p es).segments.size (p.staged.size+p.advance) a area i := by
  intro a n selected
  have h := good (a,n) (selected_member selected)
  unfold windowCheck at h
  cases read : v.backing p.staged a n with
  | error why => simp only [read] at h
  | ok area =>
    simp only [read] at h
    obtain ⟨length,frame,stationary,i,mapping⟩ := h
    exact ⟨area,i,rfl,length,frame,stationary,mapping⟩
end Patchelf.Research.MipsGrowth.Sole
