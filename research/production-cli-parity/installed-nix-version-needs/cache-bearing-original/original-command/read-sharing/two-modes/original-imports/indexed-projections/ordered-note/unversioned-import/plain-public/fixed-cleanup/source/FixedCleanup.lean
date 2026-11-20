import CleanupSource
open Patchelf.Elf ClassView MappedPathSet
namespace CachedCleanup

def fixed (src : ByteArray) (before : PathNameSource) (out : ByteArray) :
    Option (PLift ((cleanup src before out).toOption.getD out = out)) :=
  if skip : supported before = false ∨ bounded before = false then
    some ⟨Patchelf.Research.Fitting.ordinary_cleanup src out before skip⟩
  else if h : (cleanup src before out).toOption.getD out = out then some ⟨h⟩ else none

theorem accepts (h : (cleanup src before out).toOption.getD out = out) :
    fixed src before out = some ⟨h⟩ := by simp [fixed,h]

end CachedCleanup
