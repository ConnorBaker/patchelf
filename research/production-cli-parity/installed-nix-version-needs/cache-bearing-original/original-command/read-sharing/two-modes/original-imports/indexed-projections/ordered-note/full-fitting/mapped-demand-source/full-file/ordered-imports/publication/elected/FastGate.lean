import LivePlan
import CleanupSource
open Patchelf.Elf ClassView StoredNeeded MappedPathSet
namespace CleanupProof.Live
def elected (src : ByteArray) (before : PathNameSource) (ws : Words)
    (valid : Licensed src ws []) (v : View) (seen : view (emit src ws) = .ok v) :=
  if skip : supported before=false ∨ bounded before=false then
    Except.ok (ε := String) (PLift.up (Patchelf.Research.Fitting.ordinary_cleanup src (emit src ws) before skip))
  else qualify src before ws valid v seen
theorem elected_keeps {src before ws valid v seen} {p}
    (h : qualify src before ws valid v seen = .ok p) : elected src before ws valid v seen = .ok p := by
  unfold elected
  split
  · rfl
  · exact h
end CleanupProof.Live
