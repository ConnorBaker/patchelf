import ElectedObjects
import FreshSource
open Patchelf Elf ClassView MappedPathSet PoolSource
namespace SingleSource
def allInitialObjects (src raw : ByteArray) (force : Bool) :=
  fromElected src raw force SourceReads.fresh
end SingleSource
#print axioms SingleSource.allInitialObjects
