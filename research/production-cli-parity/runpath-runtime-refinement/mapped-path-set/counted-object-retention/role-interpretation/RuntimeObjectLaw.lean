import Patchelf.Elf.MappedPathSet
open Patchelf Patchelf.Elf ClassView
namespace Patchelf.Elf.ClassView.MappedPathSet

theorem runtime_object_sections (src : ByteArray) (s : PathNameSource) (r : PathNameRole)
    (sections : Array Section) :
    runtimeObjectValues src {s with view := {s.view with sections := sections}} r =
      runtimeObjectValues src s r := by
  rfl
#print axioms runtime_object_sections
end Patchelf.Elf.ClassView.MappedPathSet
