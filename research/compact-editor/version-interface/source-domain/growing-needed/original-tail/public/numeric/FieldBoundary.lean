import GrowthFields
open Editor Header FileReading

/-- Inside the original file, the physical field spelling characterizes every admitted assignment list. -/
theorem fieldAdmitted {src : ByteArray} {ws : Writes} {p : Nat} {raw : ByteArray}
    (bound : p + raw.size ≤ src.size) :
    (TailGrowth.keptOrAssigned src ws p raw).isSome = true ↔
      (Area.mk p raw.size).bytes (emit src ws) = raw := by
  let a : Area := ⟨p,raw.size⟩
  have room : a.stop ≤ src.size := bound
  have law := Fit.window src ws a room
  change (TailGrowth.keptOrAssigned src ws p raw).isSome = true ↔ a.bytes (emit src ws) = raw
  refine Iff.trans ?_ ⟨law.trans,law.symm.trans⟩
  by_cases h : Fit.projected src ws a = raw <;>
    simp [TailGrowth.keptOrAssigned,verified,show (⟨p,raw.size⟩ : Area) = a from rfl,room,h]
#print axioms fieldAdmitted
