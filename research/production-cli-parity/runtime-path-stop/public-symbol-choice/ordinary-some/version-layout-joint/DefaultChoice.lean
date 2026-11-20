import Patchelf.Elf.MappedPathSet
open Patchelf.Elf ClassView
namespace Patchelf.Elf.ClassView.MappedPathSet
def previousChoice (src : ByteArray) (source : Option PathNameSource) (raw : ByteArray)
    (force : Bool) (ordinary : Except String ByteArray) : Except String ByteArray :=
  if raw.data.contains 0 then do
    match source with
    | none => ordinary
    | some source => do
      need (hasRequestRole source raw) "no acquired DYNAMIC for counted path"
      if let .ok same := checkRaw src source raw force src then return same
      let checked := fun candidate => candidate >>= checkRaw src source raw force
      if let .ok out := checked ordinary then return out
      let text := raw.extract 0 (raw.data.findIdx (· == 0))
      if let .ok out := checked (stored src source (if force then 15 else 29) text true (some raw)) then
        return out
      if let .ok out := checked (rawSpelling src source raw force) then return out
      checked (moveRawPool src source raw force)
  else chooseSet src source raw force ordinary


theorem chooseRawSet_default (src raw : ByteArray) (source : Option PathNameSource)
    (force : Bool) (ordinary : Except String ByteArray) :
    chooseRawSet src source raw force ordinary = previousChoice src source raw force ordinary := by
  rfl
#print axioms chooseRawSet_default
end Patchelf.Elf.ClassView.MappedPathSet
