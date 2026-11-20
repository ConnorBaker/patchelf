import Patchelf.Elf.PathVersionPlacement

open Patchelf.Elf
namespace Patchelf.Elf.ClassView.PathVersionNeeds

theorem unrequested_version (name : Option ByteArray) (clear : Clear) (h : name.any clear.names.contains = false) :
    versionBytes src v r addr name clear = v.runtimeBytes (some r.layers) src addr 2 := by
  unfold versionBytes
  cases v.runtimeBytes (some r.layers) src addr 2 <;> simp [h, Bind.bind, Except.bind] <;> rfl

theorem no_clear_version :
    versionBytes src v r addr name {} = v.runtimeBytes (some r.layers) src addr 2 := by
  unfold versionBytes
  cases v.runtimeBytes (some r.layers) src addr 2 <;> simp [Bind.bind, Except.bind] <;> rfl

end Patchelf.Elf.ClassView.PathVersionNeeds
