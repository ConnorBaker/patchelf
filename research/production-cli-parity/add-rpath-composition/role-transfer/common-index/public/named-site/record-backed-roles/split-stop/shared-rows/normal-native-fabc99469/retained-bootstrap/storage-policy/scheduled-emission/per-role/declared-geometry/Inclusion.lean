import PrefixValidity
import ProjectionOnce
namespace PrefixAdd

/-- The public projected calculation accepts every original admitted by the structural law. -/
theorem Model.geometry_implies_projected (m : Model q) (old : Patchelf.Elf.ParsedElf) (valid : m.elf.IsValid)
    (h : (m.geometry old).isOk = true) : m.projectedWire valid = .ok () := by
  rw [m.wire_eq]
  cases x : m.geometry old with
  | error msg => simp [x, Except.isOk, Except.toBool] at h
  | ok grant => exact grant.down valid

end PrefixAdd
