module
public import Patchelf.Elf.StoredNeeded
import all Patchelf.Elf.StoredNeeded
@[expose] public section
open Patchelf.Elf.StoredNeeded
theorem PoolAppend.emittedAt (src : ByteArray) (ws : Words) (i : Nat) (h : i<src.size) :
    (emit src ws)[i]'(by simpa using h)=(assigned ws i).getD src[i] := at_emit h
