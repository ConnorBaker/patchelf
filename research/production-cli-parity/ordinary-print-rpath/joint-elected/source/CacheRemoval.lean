import PathScalarRecords
namespace Patchelf.Elf.ClassView.StoredRunpath
open StoredNeeded Patchelf.Research.Soname

def qualifyCacheFrame (src : ByteArray) (ws : Words) :
    Except String (PLift (((noRuntimeCache (emit src ws).size).run (emit src ws)).isOk = true)) := do
  let ⟨(_,reads),orig⟩ ← marked ((noRuntimeCache src.size).run src)
  let ⟨license⟩ ← demand (Licensed src ws reads) "changed cache observation"
  have replay := (noRuntimeCache src.size).replay orig (fun _ mem => emit_read license mem)
  return ⟨by simp [emit_size,replay,Except.isOk,Except.toBool]⟩

theorem cache_of_qualified (q : (qualifyCacheFrame src ws).isOk = true) :
    ((noRuntimeCache (emit src ws).size).run (emit src ws)).isOk = true := by
  cases e : qualifyCacheFrame src ws with
  | ok w => exact w.down
  | error => simp [e,Except.isOk,Except.toBool] at q
end Patchelf.Elf.ClassView.StoredRunpath
