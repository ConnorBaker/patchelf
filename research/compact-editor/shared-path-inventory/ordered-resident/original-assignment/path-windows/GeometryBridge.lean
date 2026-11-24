import ForcedGeometry
import WheelDirectory
open Editor Header Dynamic Acquisition FileReading
open private Row Image Row.tag rowsAt geometryOwners geometryLoad geometryQuery unique image imageAt from Editor.Dynamic

-- The original staged growing-tail client supplies these five readings.
example {src : ByteArray} {t f d s rs p l load}
    (owner : (geometryOwners t).run.run src = .ok (f,d,s))
    (rows : rowsAt f d.file (d.file.bytes src) = .ok rs)
    (ptr : unique (rs.filter (fun r => Row.tag r == 5)) "requires one DT_STRTAB" = .ok p)
    (len : unique (rs.filter (fun r => Row.tag r == 10)) "requires one DT_STRSZ" = .ok l)
    (back : (geometryLoad t ⟨0,f.headerSize⟩ d s p l).run.run src = .ok load) :
    (geometryQuery t).run.run src = .ok (NeededGeometry.shape t f d s load p l rs) :=
  NeededGeometry.fromStages owner rows ptr len back

-- Connect the independently derived image to the smaller proposed interpreter.
theorem exactPrediction (c : ForcedGeometry.Changed src ws) :
    Wheel.predicted src ws = some ⟨c.after,c.updated⟩ := by
  unfold Wheel.predicted Wheel.acquire
  have h : imageAt (View.schedule src ws) = .ok c.after := by
    simpa only [View.schedule_eq] using c.updated
  simp [witness_ok h,Except.toOption]

/-- Acquire exclusively with the original-directory and single-row construction. -/
def geometryFromSource (src : ByteArray) (tag next pool : Nat) (raw : ByteArray) :=
  (ForcedGeometry.certify src tag next pool raw).map fun c =>
    (⟨c, exactPrediction c⟩ : {g : ForcedGeometry.Changed src (ForcedGeometry.writes src tag next pool raw) //
      Wheel.predicted src (ForcedGeometry.writes src tag next pool raw) = some ⟨g.after,g.updated⟩})
