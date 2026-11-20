import BackingChoice
namespace Patchelf.Research.BackingChoice
open Elf Elf.ClassView Elf.StoredNeeded

theorem Placement.backing_size {p : Placement} (h : p.fits src) :
    (p.backing src).size = p.fresh+p.width := by
  have gap := h.1
  have bounds := h.2.1
  simp only [Placement.backing,CopyBacking.copy,ByteArray.size_append,ByteArray.size_extract,
    Nat.min_eq_left bounds]
  change src.size + (Array.replicate (p.fresh-src.size) (0 : UInt8)).size + _ = _
  rw [Array.size_replicate]
  omega

theorem Placement.license {p : Placement} (h : p.fits src) :
    Licensed (p.backing src) p.writes p.support := by
  have size := p.backing_size h
  refine ⟨fun w hw => ⟨size ▸ (h.2.2.1 w hw).1,(h.2.2.1 w hw).2⟩,?_⟩
  intro s hs
  refine ⟨size ▸ (h.2.2.2 s hs).1,?_⟩
  intro w hw j a b
  have len := (h.2.2.1 w hw).2.1
  have jlt := j.isLt
  have dis := (h.2.2.2 s hs).2 w hw
  rcases dis with e|l|r <;> omega

theorem Placement.fixed_file {p : Placement} (h : p.fits src) (old : s ∈ p.oldReads)
    (fit : s.pos+s.len ≤ src.size) : s.bytes (p.output src) = s.bytes src :=
  CopyBacking.emit_old (p.license h) (List.mem_append_left _ old) fit

theorem Placement.moved_backing {p : Placement} (h : p.fits src) (old : s ∈ p.movedReads)
    (lo : p.base ≤ s.pos) (hi : s.pos+s.len ≤ p.base+p.width) :
    (shifted (p.fresh-p.base) s).bytes (p.output src) = s.bytes src := by
  have gap := h.1
  have bounds := h.2.1
  have eq : shifted (p.fresh-p.base) s = ⟨p.fresh+(s.pos-p.base),s.len⟩ := by
    cases s; simp only [shifted,Span.mk.injEq]; exact ⟨by dsimp at *; omega,trivial⟩
  have mem : shifted (p.fresh-p.base) s ∈ p.support :=
    List.mem_append_right _ (List.mem_map.mpr ⟨s,old,rfl⟩)
  rw [eq] at mem ⊢
  have fact := CopyBacking.emit_copy (p.license h) mem gap (show s.pos-p.base+s.len ≤ p.width by omega)
  have id : p.base+(s.pos-p.base) = s.pos := by omega
  simpa only [id] using fact

end Patchelf.Research.BackingChoice
