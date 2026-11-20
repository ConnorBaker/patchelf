import Patchelf.Elf.MappedPathSet
namespace VersionSupport.Fitting
open Patchelf.Elf.ClassView

def nonPathRows (rows : Array (Nat × Nat)) : Array (Nat × Nat) :=
  rows.filter fun r => !pathTag r.1

end VersionSupport.Fitting
