import RolePlan
namespace Patchelf.Elf.ClassView.RuntimePathStop
open StoredNeeded

theorem mappedBytes {v : View} {src : ByteArray} {layers : List LoadPages} {addr len : Nat} {s : Span} (h : v.runtimeOrigin (some layers) src addr len = .ok s) :
    v.runtimeBytes (some layers) src addr len = .ok (s.bytes src) := by
  simp [View.runtimeBytes,h,pure,Except.pure]

end Patchelf.Elf.ClassView.RuntimePathStop
