import ElfTheory.Addition

namespace PathScheduleAgreement
open ElfTheory ElfTheory.Addition Editor Editor.Header

/-- The previous typed optional-slot publisher, after projecting only the bytes. -/
private def old (src name : ByteArray) (force : Bool)
    (slot : Option {s : PathFitting.Slot src name // FittingSource force s}) :=
  slot.map (fun s => emit src s.val.writes) <|>
    (prepare? src [name] (pathSelection force)).map (·.rows.output)

theorem same (src name : ByteArray) (force : Bool)
    (slot : Option {s : PathFitting.Slot src name // FittingSource force s}) :
    (writePath? src name force slot).map Subtype.val = old src name force slot := by
  cases slot with
  | some s => rfl
  | none =>
    cases prepared : prepare? src [name] (pathSelection force) with
    | none => simp [writePath?,pathSchedule?,old,prepared]
    | some p =>
      unfold writePath? pathSchedule? old
      rw [prepared]
      change some (emit src (p.input.stage ++ [(p.input.bound.root.named.file.pos,p.input.raw)])) = some p.rows.output
      simp only [emit,List.foldl_append,Removal.FilePlan.output,p.located,p.encoded]
end PathScheduleAgreement
