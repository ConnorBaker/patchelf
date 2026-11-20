import Patchelf.Elf.MappedPathSet
open Patchelf.Elf Patchelf.Elf.ClassView
namespace Patchelf.Elf.ClassView.MappedPathSet
def previousObjects (src : ByteArray) (source : PathNameSource) : Except String (List Span) := do
  let objects := (← objectLocationsWith source.view src (256^source.view.format.word) false (structuredObject src source)).filter (·.file.isSome)
  let mut reads := objects.filterMap (·.file)
  let areas := (← pools src source).map Prod.snd
  for (_,roles) in source.worlds do
    for role in roles do
      let actual ← runtimeObjects src source role
      reads := actual.filterMap (·.file) ++
        (← mappedObjectReads role.layers src.size ((objects ++ actual).map (·.memory)) areas) ++ reads
  return reads

theorem old_object_protection (src : ByteArray) (s : PathNameSource) :
    objectProtection src s = previousObjects src s := by
  unfold objectProtection objectProtectionAt previousObjects
  cases objectLocationsWith s.view src (256 ^ s.view.format.word) false (structuredObject src s) <;> simp only [bind, Except.bind, Functor.map, Except.map]
  cases pools src s <;> rfl
end Patchelf.Elf.ClassView.MappedPathSet
