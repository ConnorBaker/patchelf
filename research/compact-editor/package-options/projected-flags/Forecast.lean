import View
import Editor.AreaQuery
import Editor.Dynamic
open Editor Header Dynamic Acquisition
namespace Fit

/-- Interpret the original observation program on the proposed ordered changes. Its
    next observation is elected by the value those changes would produce. -/
def forecast (src : ByteArray) (ws : Writes) : Query α → Option α
  | .done v => some v
  | .read _ a decode k =>
    if a.stop ≤ src.size then forecast src ws (k (decode (projected src ws a 0 a.len))) else none

private theorem full (src : ByteArray) (ws : Writes) (a : Area) (room : a.stop ≤ src.size) :
    a.bytes (emit src ws) = projected src ws a 0 a.len := by
  have h := window src ws a 0 a.len room
  simpa [Area.bytes,Area.stop,ByteArray.extract_extract] using h

theorem forecast_sound (q : Query α) (ok : forecast src ws q = some v) : q.run (emit src ws) = v := by
  induction q with
  | done => simpa [forecast,Query.run] using ok
  | read eq a decode k ih =>
    by_cases bound : a.stop ≤ src.size
    · simpa only [Query.run,full _ _ _ bound] using ih _ (by simpa [forecast,bound] using ok)
    · simp [forecast,bound] at ok

/-- The parser decodes the two words of a single elected DYNAMIC row. -/
def row (f : Format) (j : Nat) : Query (Except String WordRow) :=
  .read inferInstance ⟨j*(2*f.width),2*f.width⟩ id fun b => .done (cellAt f b 0)

theorem row_run (f : Format) (j : Nat) (b : ByteArray) : (row f j).run b = cellAt f b j := by
  simp [row,Query.run,cellAt,Area.bytes,Area.stop,Nat.succ_mul,ByteArray.extract_extract]

theorem row_value (src : ByteArray) (ws : Writes) (f : Format) (j : Nat)
    (room : (j+1)*(2*f.width) ≤ src.size) :
    forecast src ws (row f j) = some (cellAt f (emit src ws) j) := by
  have bound : (⟨j*(2*f.width),2*f.width⟩ : Area).stop ≤ src.size := by simpa [Area.stop,Nat.succ_mul] using room
  rw [←row_run, row, Query.run, full _ _ _ bound]
  simp [forecast,bound,Query.run]
end Fit
