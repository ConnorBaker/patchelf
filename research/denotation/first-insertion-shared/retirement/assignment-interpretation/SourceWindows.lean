import WheelStage
open Editor Editor.Dynamic Header
open private Image Image.strtab windows from Editor.Dynamic

/-- Every source accepted by the preceding two projected reads is accepted by
    the shared reading, and conversely, even for overlapping or repeated assignments. -/
theorem sameSourceWindows (b : ByteArray) (schedule retired : Writes) (old fresh : Image) :
    (∀ x ∈ retired,
      Fit.projected b schedule ⟨(Image.strtab old).file.pos+x.1,x.2.size⟩ = x.2 ∧
      Fit.projected b schedule ⟨(Image.strtab fresh).file.pos+x.1,x.2.size⟩ = x.2) ↔
    ∀ w ∈ windows old fresh (View.schedule b schedule) retired,
      w.2.1 = w.1 ∧ w.2.2 = w.1 := by
  constructor
  · intro accepted w member
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp member
    exact accepted x hx
  · intro accepted x hx
    exact accepted _ (List.mem_map_of_mem hx)
