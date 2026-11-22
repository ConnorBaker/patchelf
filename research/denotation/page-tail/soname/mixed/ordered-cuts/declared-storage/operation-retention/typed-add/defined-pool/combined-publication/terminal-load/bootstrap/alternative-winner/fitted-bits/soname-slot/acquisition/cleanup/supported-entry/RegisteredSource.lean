import Correspondence
import Registration
open Patchelf Elf ClassView EntryObservation
namespace RegisteredSource
def bit (b : ByteArray) : Except String (Nat × List Span) := do
  let ((shift,_,value),reads) ← recorded b
  return ((value >>> shift) &&& 1,reads)
end RegisteredSource
