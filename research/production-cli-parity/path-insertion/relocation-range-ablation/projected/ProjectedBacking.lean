import RelocationGeometry

namespace Patchelf.Research.SourceStage
open Elf ClassView ClassWrites ProductionInsertion

/-- Identical elected program fields give the same complete LOAD interpretation. -/
theorem backingWith_congr (v w : View) (fileSize va len : Nat) (f g : Nat → Slot → Nat)
    (count : v.segments.size = w.segments.size) (fields : ∀ i < w.segments.size, f i = g i) :
    v.backingWith fileSize f va len = w.backingWith fileSize g va len := by
  unfold View.backingWith
  rw [count]
  have bindSame {α β : Type} {x y : Except String α} (k : α → Except String β)
      (eq : x = y) : (x >>= k) = (y >>= k) := congrArg (· >>= k) eq
  apply bindSame
  rw [Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.forIn_eq_forIn_range']
  apply List.forIn'_congr rfl rfl
  intro i member acc
  simp only [fields i (by simpa [Std.Legacy.Range.size] using member)]

variable {v : View} {src mid : ByteArray} {p : PathPlacement}
    {pool dyn ns : ClassView.Section} {s : ByteArray} {force : Bool} {old : Array (Nat × Nat)}
    {refs : Array (Nat × ByteArray)} {di po do_ : Fin v.segments.size}

theorem Materials.projected_backing
    (m : Materials v src p pool dyn ns s force old refs di po do_)
    (stage : originalStage v src p pool (insertedPool src pool s) = .ok mid)
    (va len : Nat) :
    (stagedView v src p).backing (copyPool (insertedPool src pool s) mid p.off) va len =
      v.backingWith src.size (loadFields v src p) va len := by
  let w := stagedView v src p
  obtain ⟨_,build,r⟩ := staged_reads v src p pool _ m.free m.fits m.geometry
  rw [stage] at build; cases build
  have sm := source_metadata _ _ _ m.geometry m.seen m.bounds
  have shape := table_shape (p := p) sm
  have hf := m.geometry.headerFits
  have selected := selected_program _ _ _ m.fits m.phClear sm hf
  have prior : w.pht.pos+w.segments.size*w.format.program.size ≤ p.off := by
    rw [shape.2.1,shape.2.2.1,shape.1]; exact m.afterPHT
  have fits : p.off+(insertedPool src pool s).size ≤ mid.size := by
    rw [r.size,←m.payloadSize]; exact m.copyFits
  rw [backing_after_copy _ _ _ _ va len fits prior]
  unfold View.backing
  rw [r.size]
  apply backingWith_congr _ _ _ _ _ _ _ shape.2.2.1
  intro i hi
  have count : v.segments.size = sourceHeader src .phnum := by rw [sm]; simp [metadata,tabulate]
  have base : w.phBase i = pbase src i := by simp [w,View.phBase,metadata,hf.ph]
  change le64.field mid le64.program (w.phBase i) = _
  rw [base,r.ph i (count ▸ hi),selected i (count ▸ hi)]

end Patchelf.Research.SourceStage
