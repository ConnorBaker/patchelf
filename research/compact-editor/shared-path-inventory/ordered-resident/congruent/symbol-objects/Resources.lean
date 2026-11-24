import Subscriptions
import WheelDirectory
open Editor Header Acquisition FileReading

namespace Subscriptions
deriving instance DecidableEq for Area

/-- Sufficient original resources for one key on a proposed schedule. Reuse the
    source symbol record, prove the spelling from just its assigned bytes, and
    preserve the original payload by its newly mapped file area. -/
def retained (src : ByteArray) (ws : Writes) (k : Key) (tabs : Tables)
    (dir : readDirectory (emit src ws) = .ok tabs) :
    Option {v // observe src k = .ok v ∧ observe (emit src ws) k = .ok v} := do
  let ⟨before,original⟩ ← Wheel.acquire (observe src k)
  let query := (site tabs k).run
  let ⟨safe⟩ ← verified (Fit.Local.permits query src ws = true)
  let ⟨s,record⟩ ← Wheel.acquire (query.run src)
  have row := (Fit.Local.same query src ws safe).trans record
  let ⟨names⟩ ← verified (s.name.stop ≤ src.size)
  let ⟨spelling⟩ ← verified (Fit.projected src ws s.name = k.name.push 0)
  let ⟨bounds⟩ ← verified (s.value.stop ≤ src.size)
  let ⟨kept⟩ ← verified (Header.preserves src [s.value] ws = true)
  let same := OldStorage.emit_keeps src ws [s.value] s.value kept (by simp) bounds
  let ⟨value⟩ ← verified ((s.extent,s.value.bytes src) = before)
  have n := (Fit.window src ws s.name names).trans spelling
  return ⟨before,original,by
    dsimp only [query] at row
    simp [observe,dir,bind,Except.bind,row,n,same,value,pure,Except.pure]⟩
/-- The complete schedule is supplied by the emitting operation. The qualifier
    obtains its directory evidence from the original, independently of the target. -/
def qualify (src : ByteArray) (ws : Writes) (k : Key) :
    Option {v // observe src k = .ok v ∧ observe (emit src ws) k = .ok v} := do
  let ⟨tabs,dir⟩ ← Wheel.projectedDirectory src ws
  retained src ws k tabs dir

#print axioms qualify
end Subscriptions
